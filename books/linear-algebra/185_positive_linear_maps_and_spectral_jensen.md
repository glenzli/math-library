# 第一百八十五章　正线性映射、谱 Jensen 不等式与几何平均

合同变换及其有限和均保持半正定性。一般保持半正定性的矩阵空间线性映射不一定具有有限合同和表示。本章通过单个 Hermitian 矩阵的谱投影，对任意保单位正线性映射建立谱函数的 Jensen 不等式。由此可以将前面关于矩阵几何平均的变换界推广到更宽的映射类，明确相应的正性及单位假设。

## 185.1 正线性映射的保序与保单位性

记 $M_n(\mathbb C)$ 为 $n\times n$ 复矩阵空间，取 $n,m\ge1$。设 $\Phi:M_n(\mathbb C)\to M_m(\mathbb C)$ 为复线性映射。若对所有 $T\succeq0$，有 $\Phi(T)\succeq0$，则称 $\Phi$ 为正线性映射。若还满足 $\Phi(I_n)=I_m$，则称保单位。

正线性映射将 Hermitian 矩阵映为 Hermitian 矩阵。由于任意 Hermitian 矩阵 $T$ 经谱分解可写为两个半正定矩阵之差 $T=T_+-T_-$，二者的像均为 Hermitian，故其差为 Hermitian。进一步写任意矩阵 $X=H+iK$，其中
$$
H=(X+X^*)/2,\qquad K=(X-X^*)/(2i)
$$
均为 Hermitian，则 $\Phi(X^*)=\Phi(H)-i\Phi(K)=\Phi(X)^*$。此外 $T_1\preceq T_2$ 蕴含 $T_2-T_1\succeq0$，故 $\Phi(T_1)\preceq\Phi(T_2)$。

若 $\Phi$ 保单位，从 $aI_n\preceq T\preceq bI_n$ 可推出 $aI_m\preceq\Phi(T)\preceq bI_m$。因此当 $T$ 的谱位于某个实区间 $I$，$\Phi(T)$ 的谱也在这个区间内（取 $a,b$ 为 $T$ 的最小、最大特征值）。故定义于该区间的谱函数亦可作用于输出矩阵。

例如，对任意 $S\in\mathbb C^{n\times m}$，$\Phi(T)=S^*TS$ 为正映射，且当 $S^*S=I_m$ 时保单位；转置 $\Phi(T)=T^{\mathsf T}$ 也是保单位的正线性映射，因为对于半正定 $T$, $T^{\mathsf T}=\overline T\succeq0$。当 $n\ge2$ 时，转置不能写成有限合同和，下一章会给出严格区分方法；当 $n=1$ 时，转置就是恒等映射，本身具有单项合同表示。

## 185.2 谱投影的等距压缩表示

设 $T$ 为 Hermitian 矩阵，有谱分解 $T=\sum_{j=1}^r t_j E_j$，其中 $t_j$ 为互异的实特征值，$E_j$ 为相应正交谱投影，且 $\sum_jE_j=I_n$。

若 $\Phi$ 保单位且为正映射，则 $F_j=\Phi(E_j)\succeq0$ 且 $\sum_jF_j=I_m$。各 $F_j$ 不一定为投影，亦不一定两两正交，但其半正定平方根均有定义。令
$$
V:\mathbb C^m\longrightarrow\bigoplus_{j=1}^r\mathbb C^m,\qquad
Vx=(F_1^{1/2}x,\ldots,F_r^{1/2}x).
$$
有 $V^*V=\sum_j F_j=I_m$。在直和空间上定义
$$
L=\operatorname{diag}(t_1I_m,\ldots,t_rI_m).
$$
计算得
$$
V^*LV=\sum_j t_j F_j=\Phi(T).
\tag{185.1}
$$
对定义于这些谱值上的任意函数 $f$，都有
$$
V^* f(L)V=\sum_j f(t_j)F_j=\Phi(f(T)).
\tag{185.2}
$$
无需为整个映射 $\Phi$ 构造共同的压缩表示，即可用上述等距压缩统一表示 $T$ 及其谱函数的像。

## 185.3 谱 Jensen 不等式

**定理 185.1（保单位正映射的单矩阵谱 Jensen 不等式）。** 设 $\Phi$ 为保单位的正线性映射，$T$ 为谱包含于实区间 $I$ 内的 Hermitian 矩阵。若实函数 $f$ 满足第177章所用的等距压缩 Jensen 条件
$$
f(V^*LV)\preceq V^*f(L)V
$$
（对谱在 $I$ 内的所有有限维 Hermitian $L$ 和等距嵌入 $V$），则
$$
f(\Phi(T))\preceq\Phi(f(T)).
\tag{185.3}
$$
反向压缩 Jensen 条件蕴含反向不等式。

**证明。** 由185.2的等距压缩构造，$L$ 的谱为 $t_j$，包含于 $I$；$V^*V=I_m$。应用假设，并代入 (185.1)、(185.2)，即得 (185.3)。若假设的序不等式反向，同一代入过程给出反向结论。$\square$

平方函数满足所需压缩凸性（第175章），所以对 Hermitian $T$ 有
$$
\Phi(T)^2\preceq\Phi(T^2).
\tag{185.4}
$$
这称为保单位正映射在 Hermitian 输入上的 Kadison 不等式。由 (185.1)、(185.2) 及平方压缩公式，其差为 $\Phi(T^2)-\Phi(T)^2=V^*L(I-VV^*)LV$，因此等号成立当且仅当 $\operatorname{Ran}V$ 在 $L$ 下不变。由此得到本节构造中的等号判据，而无需假设 $\Phi$ 对所有矩阵具有共同的合同和表示。对于正定 $T$，还可由逆函数压缩凸性和第176章谱凹性得到
$$
\begin{aligned}
\Phi(T)^{-1}&\preceq\Phi(T^{-1}),\\
\Phi(T)^t&\succeq\Phi(T^t)\qquad(0<t<1),\\
\log\Phi(T)&\succeq\Phi(\log T).
\end{aligned}
$$
由 $\Phi$ 保单位，正定 $T\succeq aI_n$（$a>0$）的像正定。这些结果不要求 $\Phi$ 在整个矩阵空间上具有一个共同的合同和分解，且仅适用于满足相应压缩 Jensen 条件的谱函数。

仅由正性和保单位性不能将 (185.4) 推广为任意非 Hermitian 矩阵的 Schwarz 不等式。例如转置映射在 $M_2(\mathbb C)$ 上正且保单位。取 $X=E_{12}$，有 $\Phi(X^*X)=E_{22}$，但 $\Phi(X)^*\Phi(X)=E_{11}$，因此后者并不小于等于前者。下一章建立保证该不等式的充分条件。

## 185.4 正线性映射的几何平均不等式

设 $\Phi$ 正且不必保单位，且 $\Phi(I_n)\succ0$。于是对于正定 $A$，由 $A\succeq a I_n$（某个 $a>0$）得 $\Phi(A)\succeq a\Phi(I_n)\succ0$。对给定的正定 $A,B$，构造归一化映射
$$
\Psi(Z)=\Phi(A)^{-1/2}\Phi(A^{1/2}ZA^{1/2})\Phi(A)^{-1/2}.
$$
合同与正映射的复合仍为正映射，且 $\Psi(I_n)=I_m$。因此该映射满足定理185.1的假设。

**命题 185.2（正映射对矩阵几何平均的序不等式）。** 对任意 $0\le t\le1$，有
$$
\Phi(A)\#_t\Phi(B)\succeq\Phi(A\#_t B).
\tag{185.5}
$$

**证明。** $t=0,1$ 时等号成立。对于 $0<t<1$，令 $Z=A^{-1/2}BA^{-1/2}\succ0$。对凹函数 $f(s)=s^t$ 应用定理185.1得 $\Psi(Z)^t\succeq\Psi(Z^t)$。代入定义，左端为 $(\Phi(A)^{-1/2}\Phi(B)\Phi(A)^{-1/2})^t$，右端为 $\Phi(A)^{-1/2}\Phi(A\#_t B)\Phi(A)^{-1/2}$。对两侧以 $\Phi(A)^{1/2}$ 合同，即得 (185.5)。$\square$

该结论推广了第178章对显式有限和压缩映射的结论。上述论证仅需考察归一化 Hermitian 矩阵及其谱函数的像，无需映射在整个矩阵空间上的共同合同和表示。

## 习题

<div data-mb-exercise="ch185-ex01">

**185.1** 证明 $\Phi(T)=\operatorname{tr}(T)/n$ 是从 $M_n(\mathbb C)$ 到 $\mathbb C$ 的保单位正线性映射，并用 (185.4) 推导迹的平方均值不等式。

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
