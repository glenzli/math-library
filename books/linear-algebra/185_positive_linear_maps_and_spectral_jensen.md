# 第一百八十五章　正线性映射与单矩阵谱 Jensen 不等式

对半正定矩阵作合同变换以及取若干合同的和，都会保持半正定性。但更一般的矩阵空间线性映射同样可能保持半正定性，而不一定具有这种显式的合同和分解。本章通过单个 Hermitian 矩阵的谱投影，在任意保单位的正线性映射上建立谱函数的 Jensen 不等式。由此可以将前面关于矩阵几何平均的变换界推广到更宽的映射类，并辨认其中真正需要的假设。

## 185.1 正线性映射及其矩阵序

记 $M_n(\mathbb C)$ 为 $n\times n$ 复矩阵空间，取 $n,m\ge1$。设 $\Phi:M_n(\mathbb C)\to M_m(\mathbb C)$ 为复线性映射。若对所有 $T\succeq0$，有 $\Phi(T)\succeq0$，则称 $\Phi$ 为正线性映射。若另有 $\Phi(I_n)=I_m$，则称保单位。

正线性映射自动将 Hermitian 矩阵映为 Hermitian 矩阵。因为任意 Hermitian 矩阵 $T$ 可用谱分解写成两个半正定矩阵之差 $T=T_+-T_-$，二者的像均为 Hermitian，差也为 Hermitian。进一步写任意矩阵 $X=H+iK$，其中
$$
H=(X+X^*)/2,\qquad K=(X-X^*)/(2i)
$$
均为 Hermitian，则 $\Phi(X^*)=\Phi(H)-i\Phi(K)=\Phi(X)^*$。此外 $T_1\preceq T_2$ 给出 $T_2-T_1\succeq0$，故 $\Phi(T_1)\preceq\Phi(T_2)$。

若 $\Phi$ 保单位，从 $aI_n\preceq T\preceq bI_n$ 可推出 $aI_m\preceq\Phi(T)\preceq bI_m$。因此当 $T$ 的谱位于某个实区间 $I$，$\Phi(T)$ 的谱也在这个区间内（取 $a,b$ 为 $T$ 的最小、最大特征值）。这个性质确保对输出施加区间上的谱函数是合法的。

例如，对任意 $S\in\mathbb C^{n\times m}$，$\Phi(T)=S^*TS$ 为正映射，且当 $S^*S=I_m$ 时保单位；转置 $\Phi(T)=T^{\mathsf T}$ 也是保单位的正线性映射，因为对于半正定 $T$, $T^{\mathsf T}=\overline T\succeq0$。后者并不是一般合同和的例子，下一章会给出严格区分方法。

## 185.2 从谱投影构造一次等距压缩

设 $T$ 为 Hermitian 矩阵，有谱分解 $T=\sum_{j=1}^r t_j E_j$，其中 $t_j$ 为互异的实特征值，$E_j$ 为相应正交谱投影，且 $\sum_jE_j=I_n$。

若 $\Phi$ 保单位且为正映射，则 $F_j=\Phi(E_j)\succeq0$ 且 $\sum_jF_j=I_m$。注意 $F_j$ 不必仍为投影，也不必互相正交，但其半正定平方根有定义。令
$$
V:\mathbb C^m\longrightarrow\bigoplus_{j=1}^r\mathbb C^m,\qquad
Vx=(F_1^{1/2}x,\ldots,F_r^{1/2}x).
$$
有 $V^*V=\sum_j F_j=I_m$。在该直和空间上构造
$$
L=\operatorname{diag}(t_1I_m,\ldots,t_rI_m).
$$
直接计算得到
$$
V^*LV=\sum_j t_j F_j=\Phi(T).
\tag{185.1}
$$
更一般地，对任何定义在这些谱值上的函数 $f$，都有
$$
V^* f(L)V=\sum_j f(t_j)F_j=\Phi(f(T)).
\tag{185.2}
$$
因此尽管未对 $\Phi$ 本身找到一个同时适用于所有矩阵的压缩表示，单个 $T$ 及其谱函数却可由这一次等距压缩统一描写。

## 185.3 谱 Jensen 不等式

**定理185.1。** 设 $\Phi$ 为保单位的正线性映射，$T$ 为谱在实区间 $I$ 上的 Hermitian 矩阵。若实函数 $f$ 满足第177章所用的等距压缩 Jensen 条件
$$
f(V^*LV)\preceq V^*f(L)V
$$
（对谱在 $I$ 内的所有有限维 Hermitian $L$ 和等距嵌入 $V$），则
$$
f(\Phi(T))\preceq\Phi(f(T)).
\tag{185.3}
$$
反向压缩 Jensen 条件给出反向不等式。

**证明。** 由185.2的等距压缩构造，$L$ 的谱为 $t_j$，包含于 $I$；$V^*V=I_m$。应用假设，并代入 (185.1)、(185.2)，立即得到 (185.3)。若假设的方向反转，代入过程不变，故结论方向反转。$\square$

平方函数满足所需压缩凸性（第175章），所以对 Hermitian $T$ 有
$$
\Phi(T)^2\preceq\Phi(T^2).
\tag{185.4}
$$
这就是保单位正映射在 Hermitian 输入上的 Kadison 不等式。对于正定 $T$，还可由逆函数压缩凸性和第176章谱凹性得到
$$
\begin{aligned}
\Phi(T)^{-1}&\preceq\Phi(T^{-1}),\\
\Phi(T)^t&\succeq\Phi(T^t)\qquad(0<t<1),\\
\log\Phi(T)&\succeq\Phi(\log T).
\end{aligned}
$$
因为 $\Phi$ 保单位，正定 $T\succeq aI_n$（$a>0$）的像也正定。这些结果不要求 $\Phi$ 在整个矩阵空间上具有一个共同的合同和分解，也不将任意标量凸函数都误认为满足矩阵压缩 Jensen。

不过不能仅由正性和保单位性就把 (185.4) 推广到所有非 Hermitian 矩阵的平方范数形式。例如转置映射在 $M_2(\mathbb C)$ 上正且保单位。取 $X=E_{12}$，有 $\Phi(X^*X)=E_{22}$，但 $\Phi(X)^*\Phi(X)=E_{11}$，因此后者并不小于等于前者。下一章将说明一个足以保证这种不等式的更强条件。

## 185.4 推广到非保单位的几何平均

设 $\Phi$ 正但不必保单位，且 $\Phi(I_n)\succ0$。于是对于正定 $A$，由 $A\succeq a I_n$（某个 $a>0$）得 $\Phi(A)\succeq a\Phi(I_n)\succ0$。给定正定 $A,B$，构造归一化映射
$$
\Psi(Z)=\Phi(A)^{-1/2}\Phi(A^{1/2}ZA^{1/2})\Phi(A)^{-1/2}.
$$
合同与正映射的复合仍为正，且 $\Psi(I_n)=I_m$。因此它满足定理185.1的假设。

**命题185.2。** 对任意 $0\le t\le1$，有
$$
\Phi(A)\#_t\Phi(B)\succeq\Phi(A\#_t B).
\tag{185.5}
$$

**证明。** $t=0,1$ 是等式。对于 $0<t<1$，令 $Z=A^{-1/2}BA^{-1/2}\succ0$。定理185.1的凹函数 $f(s)=s^t$ 给出 $\Psi(Z)^t\succeq\Psi(Z^t)$。代入定义，左侧为 $(\Phi(A)^{-1/2}\Phi(B)\Phi(A)^{-1/2})^t$，右侧为 $\Phi(A)^{-1/2}\Phi(A\#_t B)\Phi(A)^{-1/2}$。对两侧以 $\Phi(A)^{1/2}$ 合同，即得到 (185.5)。$\square$

这推广了第178章对显式有限和压缩映射的结论。更一般的正映射也满足该不等式，原因在于只需要作用到一个归一化 Hermitian 矩阵及其谱函数，而无须知道映射在所有矩阵上的统一表示。

## 习题

<div data-mb-exercise="ch185-ex01">

**185.1** 证明 $\Phi(T)=\operatorname{tr}(T)/n$ 是从 $M_n(\mathbb C)$ 到 $\mathbb C$ 的保单位正线性映射，并用 (185.4) 得出迹的平方均值不等式。

</div>

<div data-mb-exercise="ch185-ex02">

**185.2** 取二维压缩映射 $\Phi(T)=v^*Tv$，其中 $v=(1,1)^{\mathsf T}/\sqrt2$，以及 $T=\operatorname{diag}(1,4)$，逐项核对平方和逆函数的 Jensen 不等式。

</div>

<div data-mb-exercise="ch185-ex03">

**185.3** 证明对保单位正映射和 Hermitian $T$，有 $\|\Phi(T)\|_2\le\|T\|_2$，并说明对称谱区间的保持如何推出该结论。

</div>

<div data-mb-exercise="ch185-ex04">

**185.4** 对 $\Phi(T)=T^{\mathsf T}$ 和 $X=E_{12}$，计算 $\Phi(X^*X)-\Phi(X)^*\Phi(X)$ 并说明为何 Hermitian 输入的 Kadison 不等式没有被反驳。

</div>

<div data-mb-exercise="ch185-ex05">

**185.5** 令 $\Phi(T)=\operatorname{tr}T$、$A=\operatorname{diag}(1,9)$、$B=\operatorname{diag}(9,1)$ 与 $t=1/2$，验证 (185.5) 的两边，判断是否取等。

</div>
