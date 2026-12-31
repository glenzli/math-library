# #h-fa0c6d5a748cfba6 两个状态与首坐标读数

例 #h-2d52aac90f0ced47（两次读数恢复初值）。取 $A=\begin{bmatrix}1&1\\0&1\end{bmatrix}$、$C=\begin{bmatrix}1&0\end{bmatrix}$。两次读数为 $a,a+b$。前两个观测行分别为 $(1,0),(1,1)$。给定读数 $r,s$，唯一初值为 $(r,s-r)^{\mathsf T}$。零次和一次读数均不足以唯一识别初值。

例 #h-76c11bb69678349d（再多读数也分不出起点）。保持输出矩阵，换成 $A=\begin{bmatrix}1&0\\1&1\end{bmatrix}$。所有 $CA^k=C$，任意正步数记录的核为首坐标为零的直线。初值 $(2,1)^{\mathsf T}$ 与 $(2,3)^{\mathsf T}$ 始终读到 $2$，状态的差始终为 $(0,2)^{\mathsf T}$。没有有限次数的读数足以识别任意初值。

习题 #h-50b9d311493f3a99（前三次读数的约束）。取 $A=\begin{bmatrix}0&1\\-2&3\end{bmatrix}$、$C=\begin{bmatrix}1&0\end{bmatrix}$。求前三行观测矩阵、最少读数次数和记录 $(r,s,t)^{\mathsf T}$ 的全部初值。

解答：三行依次为 $(1,0),(0,1),(-2,3)$，故最少读两次。记录可实现当且仅当 $t=-2r+3s$，唯一初值为 $(r,s)^{\mathsf T}$。对应教材练习 2.1（ch02-ex01）与配答（ch02-ex01-answer）。
