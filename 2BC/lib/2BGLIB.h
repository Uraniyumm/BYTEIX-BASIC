#ifndef _2BGLIB_H
#define _2BGLIB_H

#pragma once

// main functions
void init_window(const char *title);
void draw_shape(const char *shape, const char *color, const char *element_name, int x, int y);
void draw_image(const char *path, const char *element_name, int x, int y);
void draw_text(const char *text, const char *element_name, int x, int y);
void remove_element(const char *element_name);
void close_window();


#endif // 2BGLIB_H