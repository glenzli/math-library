# 第四十二章　Pfaffian：反对称行列式为何是一个平方

上一章证明反对称矩阵在合同变换下由若干相同的二维块及零块组成。对偶数阶矩阵来说，这暗示其行列式有一个特殊的平方结构：每个标准二维块的贡献都可以用某个交替型系数记录下来。本章通过外代数构造一个多项式量 Pfaffian，说明它在合同变换下如何乘以坐标变换的行列式，继而证明其平方恰等于原反对称矩阵的行列式。我们还从定义推导按第一行展开的公式，以及通过反对称块 Schur 补进行计算的规则。Pfaffian 的符号和坐标排列有关，所以不能简单把它当作行列式的任意一个平方根。

## 42.1 用外积记录所有成对的贡献

固定偶数维数 $n=2m$（$m\ge1$）与一个反对称矩阵 $A^{\mathsf T}=-A$，底域取实数或复数。固定当前坐标基 $e_1,\dots,e_{2m}$ 及对偶基 $e^1,\dots,e^{2m}$。令
$$
\omega_A=\sum_{1\le i<j\le 2m}a_{ij}e^i\wedge e^j
$$
为外代数中的二阶交替形式。由于最高阶空间 $\bigwedge^{2m}V^*$ 为一维，存在唯一标量 $\operatorname{Pf}(A)$ 满足
$$
\frac1{m!}\underbrace{\omega_A\wedge\cdots\wedge\omega_A}_{m\text{ 次}}
=\operatorname{Pf}(A)\ e^1\wedge\cdots\wedge e^{2m}. \tag{42.1}
$$
这就是在指定坐标顺序中的 Pfaffian 定义。对零阶空矩阵取 $\operatorname{Pf}(\varnothing)=1$，与空外积的约定一致。对于二阶标准块 $J=\begin{pmatrix}0&1\\-1&0\end{pmatrix}$，直接得 $\operatorname{Pf}(J)=1$。

展开 (42.1) 时，只有每个坐标恰好出现一次的乘积留下，因为同一一阶形式的重复外积为零。对于不同的无交叠指标对，两种二阶块交换的符号为 $(-1)^{2\cdot2}=1$，故固定的一组无序配对在展开中会出现 $m!$ 个同符号贡献，除以 $m!$ 即只计一次。

于是可写成有限配对和。对 $\{1,\ldots,2m\}$ 的每个完全配对 $M$，按约定写为
$$
(i_1,j_1),\ldots,(i_m,j_m),
\qquad i_k<j_k,\quad i_1<\cdots<i_m.
$$
记 $s(M)$ 为排列 $(i_1,j_1,\ldots,i_m,j_m)$ 的符号，则
$$
\operatorname{Pf}(A)=\sum_M s(M)\prod_{k=1}^m a_{i_kj_k}. \tag{42.2}
$$
这也说明 Pfaffian 是矩阵上三角非对角元素中的齐次 $m$ 次多项式。其符号由排列顺序决定，而非所有配对均取正号。

## 42.2 合同变换规律与平方恒等式

**命题 42.1（合同变换）。** 对任意方阵 $S\in\mathbb F^{2m\times2m}$，无论它是否可逆，
$$
\operatorname{Pf}(S^{\mathsf T}AS)=\det(S)\operatorname{Pf}(A). \tag{42.3}
$$

**证明。** 将 $S$ 视作线性映射，记其对外形式的拉回为 $S^*$，即 $(S^*\phi)(v)=\phi(Sv)$ 对一阶形式成立，再与外积相容地延伸。注意这里的 $S^*$ 是外形式的拉回，不表示共轭转置。二阶形式 $\omega_A$ 的拉回恰是 $\omega_{S^{\mathsf T}AS}$。最高阶外形式的拉回乘以 $\det S$：
$$
S^*(e^1\wedge\cdots\wedge e^{2m})
=(\det S)e^1\wedge\cdots\wedge e^{2m}.
$$
对 (42.1) 两边一并拉回，并利用拉回与外积相容，比较同一个最高阶基形式的系数，便得到 (42.3)。$\square$

特别地，交换两个坐标（同时交换矩阵对应的行、列）会给 Pfaffian 乘以 $-1$，却不改变行列式。固定坐标顺序对这个量非常重要。

**定理 42.2（Pfaffian 平方恒等式）。** 对任意偶数阶实或复反对称矩阵，有
$$
\det A=\operatorname{Pf}(A)^2.
$$

**证明。** 若 $A$ 非奇异，由第四十一章交替型标准形，可取可逆 $S$ 使
$$
S^{\mathsf T}AS=\underbrace{J\oplus\cdots\oplus J}_{m\text{ 个}} .
$$
右边的行列式为 $1$。它的 Pfaffian 也为 $1$：二阶形式为 $\sum_{k=1}^m e^{2k-1}\wedge e^{2k}$，取 $m$ 次外积后只有每个标准块各出现一次时非零，且系数为 $m!$、符号正。于是由合同式和普通行列式乘法得
$$
\det(S)\operatorname{Pf}(A)=1,
\qquad
\det(S)^2\det A=1.
$$
消去 $\det S\ne0$，得到所求恒等式。

若 $A$ 奇异，同样可将它合同化成 $J^{\oplus r}\oplus0$，其中 $r<m$。右边二阶形式只使用前 $2r$ 个坐标，而任何 $m$ 次外积包含 $2m>2r$ 个一阶因子，必有某个坐标重复，故其 Pfaffian 为零。由 (42.3) 以及 $\det S\ne0$ 得 $\operatorname{Pf}(A)=0$；同时 $\det A=0$，恒等式仍成立。$\square$

特别地，实反对称矩阵若阶数为偶数，则行列式非负。但是 Pfaffian 本身可正、可负、可零，不能从非负行列式单独确定其符号。奇数阶反对称矩阵行列式恒为零（第四十一章），此处的最高阶二次外积定义则只用于偶数阶矩阵。

## 42.3 按第一行展开与四阶精确公式

定义 $A^{\widehat i\widehat j}$ 表示删除矩阵第 $i,j$ 行以及同样的第 $i,j$ 列后保留所得的 $(2m-2)$ 阶矩阵，剩余坐标仍按原相对顺序排列。

**命题 42.3（Pfaffian 递推展开）。** 对任意偶数阶反对称矩阵，
$$
\operatorname{Pf}(A)=
\sum_{j=2}^{2m}(-1)^j a_{1j}\operatorname{Pf}(A^{\widehat1\widehat j}). \tag{42.4}
$$

**证明。** 在所有完全配对中，将含指标 $1$ 的一对固定为 $(1,j)$。由于每个配对第一元素最小者为 $1$，这对处于 (42.2) 的第一位。因此剩余排列的符号贡献，一方面来自将 $j$ 从原顺序的第 $j$ 位移动到第 $2$ 位，这需要 $j-2$ 次相邻交换，符号为 $(-1)^{j-2}=(-1)^j$；另一方面来自剩余坐标的配对排列符号。固定 $j$ 对全部剩余配对求和，恰为保持原相对顺序的子矩阵 Pfaffian。再对 $j$ 求和，得到 (42.4)。$m=1$ 时被删去的子矩阵是空矩阵，约定给出 $\operatorname{Pf}(A)=a_{12}$。$\square$

对四阶矩阵，将其上三角非对角元记为 $a_{12},a_{13},a_{14},a_{23},a_{24},a_{34}$。递推式化为
$$
\operatorname{Pf}(A)
=a_{12}a_{34}-a_{13}a_{24}+a_{14}a_{23}. \tag{42.5}
$$
这是三个完全配对的有符号和。例如若这些元素依次取 $(2,1,3,4,-1,2)$，Pfaffian 等于 $2\cdot2-1\cdot(-1)+3\cdot4=17$，行列式因平方恒等式等于 $289$。若交换任意两个坐标，行列式保持 $289$，但 Pfaffian 变为 $-17$。

## 42.4 反对称块消元时的 Pfaffian 乘积公式

设 $A$ 是可逆的 $2r$ 阶反对称矩阵、$D$ 是 $2s$ 阶反对称矩阵，$B\in\mathbb F^{2r\times2s}$，组成反对称块矩阵
$$
M=\begin{pmatrix}A&B\\-B^{\mathsf T}&D\end{pmatrix}.
$$
这里两个方形对角块都有偶数阶，并按照先 $A$ 块、再 $D$ 块的固定顺序排列坐标。由第三十七章的 Schur 补形式，剩余矩阵为
$$
T=D+B^{\mathsf T}A^{-1}B .
$$
因 $(A^{-1})^{\mathsf T}=-A^{-1}$，可知 $T^{\mathsf T}=-T$。

**命题 42.4（偶数阶块对角的乘法性）。** 对分别为偶数阶的反对称矩阵 $A,T$，且固定块排列顺序，有
$$
\operatorname{Pf}(A\oplus T)=\operatorname{Pf}(A)\operatorname{Pf}(T).
$$

**证明。** 设两块阶数为 $2r,2s$。对应二阶形式是 $\omega_A+\omega_T$，前者仅用第一组坐标，后者仅用第二组。两者的外积交换，故二项式展开成立。取 $(r+s)$ 次外积时，只有含恰好 $r$ 个 $\omega_A$ 因子和 $s$ 个 $\omega_T$ 因子的项才可能非零；若任一组更多，会超过其独立坐标数。因此
$$
\frac{(\omega_A+\omega_T)^{\wedge(r+s)}}{(r+s)!}
=\frac{\omega_A^{\wedge r}}{r!}\wedge\frac{\omega_T^{\wedge s}}{s!}.
$$
对应的最高阶基形式按原先块顺序相接，符号为正，比较系数得乘法性。$\square$

**定理 42.5（块消元的 Pfaffian 公式）。** 在上述 $M$ 的设定下，
$$
\operatorname{Pf}(M)=\operatorname{Pf}(A)\,
\operatorname{Pf}(D+B^{\mathsf T}A^{-1}B). \tag{42.6}
$$

**证明。** 取
$$
S=\begin{pmatrix}I_{2r}&-A^{-1}B\\0&I_{2s}\end{pmatrix}.
$$
它可逆，行列式为一。由于 $A^{\mathsf T}=-A$，普通转置给
$$
S^{\mathsf T}=
\begin{pmatrix}I_{2r}&0\\ B^{\mathsf T}A^{-1}&I_{2s}\end{pmatrix}.
$$
直接相乘（也可对第三十七章的反对称块形式应用消元恒等式）得 $S^{\mathsf T}MS=A\oplus T$。由命题 42.1，合同变换的 Pfaffian 乘数为 $\det S=1$；再用命题 42.4 得 (42.6)。$\square$

只要领先块可逆，就能用这个公式在消去一组偶数个坐标后把 Pfaffian 化为更小的 Pfaffian 与一个已知因子的乘积。若具体想先消去的反对称块奇异，可以寻找另一组非零配对坐标并作置换，跟踪 Pfaffian 的符号；绝不能不作判断就将 $A^{-1}$ 替换为任意广义逆。对于一个非零反对称矩阵，至少存在非零非对角元，因而在某一坐标对上有可逆二阶主块，这解释了为什么逐对消元能够作为机械的有限计算方法。若剩余正偶数阶矩阵全为零，它的 Pfaffian 就为零；若没有剩余坐标，则空矩阵约定为一。

## 习题

<div data-mb-exercise="ch42-ex01">

**42.1** 对四阶反对称矩阵，上三角元素依序为 $(a_{12},a_{13},a_{14},a_{23},a_{24},a_{34})=(2,-1,3,4,5,6)$。用 (42.5) 计算 Pfaffian，再求其行列式。

</div>

<div data-mb-exercise="ch42-ex02">

**42.2** 令 $A=J\oplus J$。求它的 Pfaffian 和行列式。若同时交换第一、第二行及第一、第二列，分别给出新的 Pfaffian 和行列式，并解释符号差异。

</div>

<div data-mb-exercise="ch42-ex03">

**42.3** 令四阶反对称矩阵 $A$ 的上三角元素只有 $a_{12}=3$ 非零。计算它的秩、Pfaffian 与行列式，并由 (42.1) 说明为什么二阶形式的平方在这里为零。

</div>

<div data-mb-exercise="ch42-ex04">

**42.4** 令 $A=2J,D=3J,B=I_2$，构造 $M=\begin{pmatrix}A&B\\-B^{\mathsf T}&D\end{pmatrix}$。用 (42.6) 求 $\operatorname{Pf}(M)$，并用四阶展开公式独立核对。

</div>

<div data-mb-exercise="ch42-ex05">

**42.5** 固定 $A=J$，令 $S=\begin{pmatrix}2&1\\0&3\end{pmatrix}$。计算 $S^\mathsf TAS$、其 Pfaffian 及行列式，核对 (42.3) 和平方恒等式；若把 $S$ 改成 $\operatorname{diag}(1,0)$，同样核对这两个等式。

</div>
