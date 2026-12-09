(* This file is part of the Catala compiler, a specification language for tax
   and social benefits computation rules. Copyright (C) 2020 Inria, contributor:
   Denis Merigoux <denis.merigoux@inria.fr>, Alain Delaët-Tixeuil
   <alain.delaet--tixeuil@inria.fr>

   Licensed under the Apache License, Version 2.0 (the "License"); you may not
   use this file except in compliance with the License. You may obtain a copy of
   the License at

   http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS, WITHOUT
   WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the
   License for the specific language governing permissions and limitations under
   the License. *)

(* Catala dates have day precision in the proleptic Gregorian calendar. Use
   March-based 400-year cycles for conversion to/from Unix days, following
   Howard Hinnant's calendar algorithms:
   https://howardhinnant.github.io/date_algorithms.html *)
let timestamp date =
  let year, month, day = Catala_runtime.date_to_years_months_days date in
  let year = Z.(of_int year - of_int (if month < 3 then 1 else 0)) in
  let era, year_in_era = Z.ediv_rem year (Z.of_int 400) in
  let march_month = if month < 3 then month + 9 else month - 3 in
  let ordinal = (((153 * march_month) + 2) / 5) + day - 1 in
  let day_in_era =
    Z.(
      (year_in_era * of_int 365)
      + (year_in_era / of_int 4)
      - (year_in_era / of_int 100)
      + of_int ordinal)
  in
  Z.(((era * of_int 146097) + day_in_era - of_int 719468) * of_int 86400)

(* The wider calendar arithmetic fits a signed 64-bit year, three signed
   63-bit period components, and the final multiplication by 86400. *)
let format ppf =
  Format.pp_print_string ppf
    {|  function automatic logic signed [95:0] catala_floor_div(
    input logic signed [95:0] n, input logic signed [95:0] positive
  );
    catala_floor_div = n / positive - ((n % positive < 0) ? 96'sd1 : 96'sd0);
  endfunction

  function automatic logic signed [95:0] catala_month_days(
    input logic signed [95:0] year, input logic signed [95:0] month
  );
    case (month)
      96'sd2: catala_month_days =
        (year % 400 == 0 || (year % 4 == 0 && year % 100 != 0)) ? 96'sd29 : 96'sd28;
      96'sd4, 96'sd6, 96'sd9, 96'sd11: catala_month_days = 30;
      default: catala_month_days = 31;
    endcase
  endfunction

  function automatic logic [191:0] catala_date_parts(
    input logic signed [63:0] timestamp
  );
    logic signed [63:0] march_days, era, ordinal, year, month, day;
    logic signed [63:0] year_in_era, day_in_year, march_month;
    begin
      march_days = timestamp / 86400 + 719468;
      era = 64'(catala_floor_div(96'(march_days), 96'sd146097));
      ordinal = march_days - era * 146097;
      year_in_era = (ordinal - ordinal / 1460 + ordinal / 36524 - ordinal / 146096) / 365;
      day_in_year = ordinal - (365 * year_in_era + year_in_era / 4 - year_in_era / 100);
      march_month = (5 * day_in_year + 2) / 153;
      month = march_month + (march_month < 10 ? 64'sd3 : -64'sd9);
      year = era * 400 + year_in_era + (month < 3 ? 64'sd1 : 64'sd0);
      day = day_in_year - (153 * march_month + 2) / 5 + 1;
      catala_date_parts = {year, month, day};
    end
  endfunction

  function automatic logic signed [95:0] catala_unix_days(
    input logic signed [95:0] year, month, day
  );
    logic signed [95:0] march_year, era, year_in_era, march_month, ordinal;
    begin
      march_year = year - (month < 3 ? 96'sd1 : 96'sd0);
      era = catala_floor_div(march_year, 96'sd400);
      year_in_era = march_year - era * 400;
      march_month = month + (month < 3 ? 96'sd9 : -96'sd3);
      ordinal = 365 * year_in_era + year_in_era / 4 - year_in_era / 100
                  + (153 * march_month + 2) / 5 + day - 1;
      catala_unix_days = era * 146097 + ordinal - 719468;
    end
  endfunction

  // Calendar helpers return {fatal, signed Unix seconds}.
  function automatic logic [64:0] catala_date_result(
    input logic signed [95:0] unix_days, input logic invalid
  );
    logic signed [95:0] timestamp;
    begin
      timestamp = unix_days * 86400;
      catala_date_result = {
        invalid || timestamp != 96'($signed(timestamp[63:0])), timestamp[63:0]
      };
    end
  endfunction

  function automatic logic [64:0] catala_make_date(
    input logic signed [63:0] year, month, day
  );
    logic invalid;
    begin
      invalid = month < 1 || month > 12 || day < 1 ||
        96'(day) > catala_month_days(96'(year), 96'(month));
      catala_make_date = catala_date_result(
        catala_unix_days(96'(year), 96'(month), 96'(day)), invalid
      );
    end
  endfunction

  function automatic logic [64:0] catala_last_day(
    input logic signed [63:0] timestamp
  );
    logic signed [63:0] year, month, day;
    logic signed [95:0] last;
    begin
      {year, month, day} = catala_date_parts(timestamp);
      last = catala_month_days(96'(year), 96'(month));
      catala_last_day = catala_make_date(year, month, 64'(last));
    end
  endfunction

  function automatic logic catala_calendar_overflow(input logic signed [95:0] component);
    catala_calendar_overflow = component != 96'($signed(component[62:0]));
  endfunction

  function automatic logic [64:0] catala_shift_date(
    input logic signed [63:0] timestamp,
    input logic signed [62:0] years, months, days,
    input logic [1:0] rounding
  );
    logic signed [63:0] start_year, start_month, start_day;
    logic signed [95:0] shifted_year, shifted_month, serial_month, year, month, day, last;
    logic invalid;
    begin
      {start_year, start_month, start_day} = catala_date_parts(timestamp);
      shifted_year = 96'(start_year) + 96'(years);
      shifted_month = 96'(start_month) + 96'(months);
      serial_month = shifted_year * 12 + shifted_month - 1;
      year = catala_floor_div(serial_month, 96'sd12);
      month = serial_month - year * 12 + 1;
      day = 96'(start_day);
      last = catala_month_days(year, month);
      invalid = (day > last && rounding == 0) ||
        catala_calendar_overflow(shifted_year) ||
        catala_calendar_overflow(shifted_month) ||
        catala_calendar_overflow(year);
      if (day > last)
        day = last + (rounding == 2 ? 96'sd1 : 96'sd0);
      catala_shift_date = catala_date_result(
        catala_unix_days(year, month, day) + 96'(days),
        invalid || catala_calendar_overflow(day + 96'(days))
      );
    end
  endfunction
|}
