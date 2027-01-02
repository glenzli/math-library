# 第四十二章　Pfaffian 恒等式与反对称块消元

本章利用外代数定义偶数阶反对称矩阵的 Pfaffian，推导其配对展开、合同变换公式及平方恒等式，并证明按首行递推的展开公式、块对角乘法性和反对称块 Schur 补的消元公式。Pfaffian 依赖坐标的次序，而非仅由行列式确定。

## 42.1 Pfaffian 的外代数定义与配对展开

固定偶数维数 $n=2m$（$m\ge1$）与一个反对称矩阵 $A^{\mathsf T}=-A$，底域取实数或复数。固定坐标基 $e_1,\dots,e_{2m}$ 及对偶基 $e^1,\dots,e^{2m}$。令
$$
\omega_A=\sum_{1\le i<j\le 2m}a_{ij}e^i\wedge e^j
$$
为外代数中的二阶交替形式。由于最高阶空间 $\bigwedge^{2m}V^*$ 为一维，存在唯一标量 $\operatorname{Pf}(A)$ 满足
$$
\frac1{m!}\underbrace{\omega_A\wedge\cdots\wedge\omega_A}_{m\text{ 次}}
=\operatorname{Pf}(A)\ e^1\wedge\cdots\wedge e^{2m}. \tag{42.1}
$$
上述等式定义了给定坐标次序下的 Pfaffian。对零阶空矩阵取 $\operatorname{Pf}(\varnothing)=1$，与空外积的约定一致。对于二阶标准块 $J=\begin{pmatrix}0&1\\-1&0\end{pmatrix}$，由定义得 $\operatorname{Pf}(J)=1$。

展开 (42.1) 时，仅每个坐标指标恰出现一次的外积项可能非零，因为同一一阶形式的重复外积为零。对于互不相交的指标对，相应二阶形式交换的符号为 $(-1)^{2\cdot2}=1$，故固定的一组无序配对在展开中会出现 $m!$ 个同符号贡献，除以 $m!$ 后每组配对只计一次。

由此得到如下有限配对和。对 $\{1,\ldots,2m\}$ 的每个完全配对 $M$，按下述次序排列
$$
(i_1,j_1),\ldots,(i_m,j_m),
\qquad i_k<j_k,\quad i_1<\cdots<i_m.
$$
记 $s(M)$ 为排列 $(i_1,j_1,\ldots,i_m,j_m)$ 的符号，则
$$
\operatorname{Pf}(A)=\sum_M s(M)\prod_{k=1}^m a_{i_kj_k}. \tag{42.2}
$$
这也说明 Pfaffian 是矩阵上三角非对角元的齐次 $m$ 次多项式。其符号由排列顺序决定，而非所有配对均取正号。

## 42.2 Pfaffian 合同变换公式与平方恒等式

**命题 42.1（合同变换）。** 对任意方阵 $S\in\mathbb F^{2m\times2m}$，无论它是否可逆，
$$
\operatorname{Pf}(S^{\mathsf T}AS)=\det(S)\operatorname{Pf}(A). \tag{42.3}
$$

**证明。** 视 $S$ 为线性映射，记其对外形式的拉回为 $S^*$，即 $(S^*\phi)(v)=\phi(Sv)$ 对一阶形式成立，再按与外积相容的方式延拓至外代数。注意这里的 $S^*$ 是外形式的拉回，不表示共轭转置。二阶形式 $\omega_A$ 的拉回为 $\omega_{S^{\mathsf T}AS}$。最高阶外形式的拉回乘以 $\det S$：
$$
S^*(e^1\wedge\cdots\wedge e^{2m})
=(\det S)e^1\wedge\cdots\wedge e^{2m}.
$$
对 (42.1) 两边施行拉回，并利用拉回与外积相容，比较同一个最高阶基形式的系数，即得 (42.3)。$\square$

特别地，交换两个坐标（同时交换矩阵对应的行、列）使 Pfaffian 乘以 $-1$，却不改变行列式。因此 Pfaffian 依赖坐标的排列次序。

**定理 42.2（Pfaffian 平方恒等式）。** 对任意偶数阶实或复反对称矩阵，有
$$
\det A=\operatorname{Pf}(A)^2.
$$

**证明。** 若 $A$ 非奇异，由第四十一章交替型标准形，可取可逆 $S$ 使
$$
S^{\mathsf T}AS=\underbrace{J\oplus\cdots\oplus J}_{m\text{ 个}} .
$$
等式右侧块对角矩阵的行列式为 $1$。其 Pfaffian 同样为 $1$：二阶形式为 $\sum_{k=1}^m e^{2k-1}\wedge e^{2k}$，取 $m$ 次外积后只有每个标准块恰出现一次的项非零，且系数为 $m!$、符号为正。于是由 Pfaffian 的合同变换公式及行列式乘法性得
$$
\det(S)\operatorname{Pf}(A)=1,
\qquad
\det(S)^2\det A=1.
$$
利用 $\det S\ne0$ 消去相应因子，得到所求恒等式。

若 $A$ 奇异，同样可通过可逆合同变换化为 $J^{\oplus r}\oplus0$，其中 $r<m$。所得二阶形式仅含前 $2r$ 个坐标，而任何 $m$ 次外积包含 $2m>2r$ 个一阶因子，必有一阶基形式重复出现，故其 Pfaffian 为零。由 (42.3) 以及 $\det S\ne0$ 得 $\operatorname{Pf}(A)=0$；同时 $\det A=0$，恒等式仍成立。$\square$

特别地，实反对称矩阵若阶数为偶数，则行列式非负。但是 Pfaffian 本身可正、可负、可零，故仅凭行列式不能确定 Pfaffian 的符号。奇数阶反对称矩阵行列式恒为零（第四十一章），此处的最高次外幂定义则只用于偶数阶矩阵。

## 42.3 首行递推及四阶展开公式

定义 $A^{\widehat i\widehat j}$ 表示删除矩阵第 $i,j$ 行及相同指标的第 $i,j$ 列后所得的 $(2m-2)$ 阶矩阵，剩余坐标仍按原相对顺序排列。

**命题 42.3（Pfaffian 递推展开）。** 对任意偶数阶反对称矩阵，
$$
\operatorname{Pf}(A)=
\sum_{j=2}^{2m}(-1)^j a_{1j}\operatorname{Pf}(A^{\widehat1\widehat j}). \tag{42.4}
$$

**证明。** 在所有完全配对中，固定包含指标 $1$ 的配对为 $(1,j)$。由于各配对第一指标中的最小者为 $1$，该对位于 (42.2) 的第一位。因此剩余排列的符号贡献，一方面来自将 $j$ 从原顺序的第 $j$ 位移动到第 $2$ 位，需要 $j-2$ 次相邻交换，符号为 $(-1)^{j-2}=(-1)^j$；另一方面为剩余指标的配对排列符号。固定 $j$，对剩余指标的全部配对求和，即为相应子矩阵的 Pfaffian（指标保持原相对次序）。最后对 $j$ 求和，得到 (42.4)。$m=1$ 时被删去的子矩阵是空矩阵，约定给出 $\operatorname{Pf}(A)=a_{12}$。$\square$

对四阶矩阵，将其上三角非对角元记为 $a_{12},a_{13},a_{14},a_{23},a_{24},a_{34}$。递推式化为
$$
\operatorname{Pf}(A)
=a_{12}a_{34}-a_{13}a_{24}+a_{14}a_{23}. \tag{42.5}
$$
该公式对应四个指标的三个可能配对及其排列符号。例如若这些元素依次取 $(2,1,3,4,-1,2)$，Pfaffian 等于 $2\cdot2-1\cdot(-1)+3\cdot4=17$，行列式因平方恒等式等于 $289$。若交换任意两个坐标，行列式保持 $289$，但 Pfaffian 变为 $-17$。

## 42.4 Pfaffian 的块乘法性及 Schur 补消元公式

设 $A$ 是可逆的 $2r$ 阶反对称矩阵、$D$ 是 $2s$ 阶反对称矩阵，$B\in\mathbb F^{2r\times2s}$，构成反对称块矩阵
$$
M=\begin{pmatrix}A&B\\-B^{\mathsf T}&D\end{pmatrix}.
$$
两个对角块均为偶数阶，坐标按先 $A$ 块、再 $D$ 块的固定次序排列。由第三十七章的 Schur 补形式，消去主块后的 Schur 补为
$$
T=D+B^{\mathsf T}A^{-1}B .
$$
因 $(A^{-1})^{\mathsf T}=-A^{-1}$，可知 $T^{\mathsf T}=-T$。

**命题 42.4（偶数阶块对角的乘法性）。** 对分别为偶数阶的反对称矩阵 $A,T$，且固定块排列顺序，有
$$
\operatorname{Pf}(A\oplus T)=\operatorname{Pf}(A)\operatorname{Pf}(T).
$$

**证明。** 设两块阶数为 $2r,2s$。对应二阶形式是 $\omega_A+\omega_T$，前者仅用第一组坐标，后者仅用第二组。二者为偶次形式，故外积交换，可以使用二项式展开。取 $(r+s)$ 次外积时，只有含恰好 $r$ 个 $\omega_A$ 因子和 $s$ 个 $\omega_T$ 因子的项才可能非零；若任一组的因子数更多，相应外积次数将超过该组坐标空间的维数。因此
$$
\frac{(\omega_A+\omega_T)^{\wedge(r+s)}}{(r+s)!}
=\frac{\omega_A^{\wedge r}}{r!}\wedge\frac{\omega_T^{\wedge s}}{s!}.
$$
对应的最高阶基形式按原分块次序作外积，符号为正，比较系数得乘法性。$\square$

**定理 42.5（块消元的 Pfaffian 公式）。** 在上述 $M$ 的设定下，
$$
\operatorname{Pf}(M)=\operatorname{Pf}(A)\,
\operatorname{Pf}(D+B^{\mathsf T}A^{-1}B). \tag{42.6}
$$

**证明。** 取
$$
S=\begin{pmatrix}I_{2r}&-A^{-1}B\\0&I_{2s}\end{pmatrix}.
$$
它可逆，行列式为一。由于 $A^{\mathsf T}=-A$，转置得
$$
S^{\mathsf T}=
\begin{pmatrix}I_{2r}&0\\ B^{\mathsf T}A^{-1}&I_{2s}\end{pmatrix}.
$$
直接相乘（或使用第三十七章的分块消元恒等式）得 $S^{\mathsf T}MS=A\oplus T$。由命题 42.1，Pfaffian 在该合同变换下的乘法因子为 $\det S=1$；再用命题 42.4 得 (42.6)。$\square$

在左上主块可逆时，该公式将原矩阵的 Pfaffian 表示为主块的 Pfaffian 与 Schur 补的 Pfaffian 的乘积。若初选反对称主块奇异，可以寻找另一组非零配对坐标并作置换，按置换的行列式修正 Pfaffian 的符号；一般不能将 $A^{-1}$ 直接替换为广义逆。对于一个非零反对称矩阵，至少存在非零非对角元，因而在某一坐标对上有可逆二阶主块，故可按二维可逆主块逐次消元，在有限步内计算 Pfaffian。若余下非空偶数阶矩阵为零矩阵，它的 Pfaffian 就为零；若没有剩余坐标，则空矩阵约定为一。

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
