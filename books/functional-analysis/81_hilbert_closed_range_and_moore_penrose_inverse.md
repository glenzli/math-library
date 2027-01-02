# 第八十一章　Hilbert 空间的闭值域与 Moore–Penrose 逆

无穷维 Hilbert 空间中的最小二乘问题未必存在最优解。判断其可解性及稳定性，需要研究原算子的值域闭性，以及限制在核的正交补上的算子范数下界。本章建立闭值域定理及伴随算子的相应下界，并构造 Moore–Penrose 广义逆。

## 81.1 去掉核，再量剩下方向的下界

设 $T:H\to K$ 为 Hilbert 空间之间的有界线性算子，写 $N=\ker T$、$M=N^\perp$、$R=\operatorname{ran}T$。由伴随的定义，

$$
R^\perp=\ker T^*,\qquad \overline{\operatorname{ran}T^*}=M.
$$

若 $T\ne0$，定义约化最小模（亦称缩减下界）

$$
\gamma(T)=\inf_{\substack{x\in M\\\|x\|=1}}\|Tx\|.
$$

当 $\gamma(T)>0$，若 $Tx_j$ 在 $K$ 中收敛，可将 $x_j$ 正交投影到 $M$ 而不改变像。由范数下界知投影所得序列为 Cauchy 列，故像列的极限属于值域。反之，若 $R$ 闭，$B=T|_M:M\to R$ 是 Banach 空间间有界线性双射，由有界逆定理知其逆有界，所以 $\gamma(T)>0$，且 $\|B^{-1}\|=1/\gamma(T)$。因此范数下界应在核的正交补上考察；即使 $R$ 闭，若算子的核非零，则在整个单位球面上的下确界为零。

## 81.2 伴随有同一个缩减下界

若 $R$ 闭，$T^*$ 在 $R^\perp$ 上为零，其在 $R$ 上的限制可识别为 $B^*:R\to M$。由于 $B^*$ 可逆，且 $(B^*)^{-1}=(B^{-1})^*$，故 $\operatorname{ran}T^*=M$，为闭子空间，且

$$
\gamma(T^*)=\frac1{\|(B^*)^{-1}\|}
            =\frac1{\|B^{-1}\|}=\gamma(T).
$$

若先知道 $\operatorname{ran}T^*$ 闭，可对 $T^*$ 运用同样的方向，得到 $T^{**}=T$ 的值域闭。零算子时两边都是零子空间，闭性显然；不必将单位球为空的缩减下界硬套进去。闭性与稳定下界是同一个现象的两种说法，也让我们能够从测试空间里更容易获得的伴随估计回到原方程。

## 81.3 最小二乘、最小范数与不达到

当 $R$ 闭时，令

$$
T^\dagger=B^{-1}P_R:K\to H
$$

（零算子时取 $T^\dagger=0$）。任取目标向量 $y$，若距离 $\|Tx-y\|$ 取得最小值，则必有 $Tx=P_Ry$，因为 $y-P_Ry$ 与 $R$ 正交。此时任意两个最小二乘解相差一个 $N$ 中的向量，而 $T^\dagger y$ 在 $M$ 中，与核子空间正交，故为最小二乘解中的唯一最小范数解。由定义可得

$$
TT^\dagger=P_R,\qquad T^\dagger T=P_M,\qquad
\|T^\dagger\|=1/\gamma(T)\quad(T\ne0).
$$

两个正交投影正是 Moore–Penrose 条件里的自伴部分。一般的有界算子即使值域不闭，最小二乘的下确界仍是 $\|y-P_{\overline R}y\|$，但只有 $P_{\overline R}y\in R$ 才能达到。例如在 $\ell^2$ 上置 $Te_n=e_n/n$，值域稠密但不闭，$y=(1/n)_{n\ge1}$ 可以用截断的像逼近；若 $Tx=y$ 则所有 $x_n=1$，不属于 $\ell^2$，因此最优残差零无法达到。在仍能求最小范数解的稠密定义域 $R+R^\perp$ 上，广义逆不再是有界算子：可用 $\|x_j\|=1$、$x_j\in M$、$\|Tx_j\|\to0$ 直接见到。

## 81.4 习题

<div data-mb-exercise="ch81-ex01">

**1. 分开核与残差。** 令 $T:\mathbb R^3\to\mathbb R^4$ 由 $T(x_1,x_2,x_3)=(2x_1,x_2,0,0)$ 给出。求 $\gamma(T),T^\dagger,TT^\dagger,T^\dagger T$，并对任意 $y$ 写出最小残差范数。

</div>

<div data-mb-exercise="ch81-ex02">

**2. 同一个和的最小范数。** 令 $T(x_1,x_2)=(x_1+x_2,0)$。求 $\gamma(T)$ 和 $T^\dagger(y_1,y_2)$，并通过正交投影或直接最小化验证结果。

</div>

<div data-mb-exercise="ch81-ex03">

**3. 右移的值域。** 若 $T(x_1,x_2,\ldots)=(0,x_1,x_2,\ldots)$ 作用于 $\ell^2$，求 $T^*$、两个缩减下界及 $T^\dagger$。说明该算子具有闭值域但并非满射。

</div>

<div data-mb-exercise="ch81-ex04">

**4. 稠密不等于可解。** 设 $\alpha>0$、$Te_n=n^{-\alpha}e_n$，目标向量为 $y_n=n^{-p}$，$p>1/2$。给出最小二乘解存在的充要条件，并计算无解时残差范数的下确界。

</div>

<div data-mb-exercise="ch81-ex05">

**5. 小扰动可以破坏闭值域吗？** 若 $T$ 单射且 $\gamma(T)>0$，证明 $\|E\|<\gamma(T)$ 时 $T+E$ 仍单射且有闭值域。再构造具有非零核的闭值域算子，使存在任意小的扰动令其值域不闭。

</div>

[本章习题解答](SOLUTIONS.md#第八十一章)
