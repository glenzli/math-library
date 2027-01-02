# 第五十九章　闭凸集的度量投影与距离估计

上一章证明有限维欧氏空间中的非空闭凸集有唯一最近点，因此可以定义全空间上的最近点投影。该投影一般不是线性映射，但具有非扩张性。本章由最近点的变分判据出发，证明投影及其残差都具有非扩张性，并给出二者的平方范数不等式。随后研究距离函数和平方距离的变化，证明平方距离函数在全空间连续可微。

## 59.1 投影映射与残差映射

固定 $n$ 维实欧氏空间 $\mathbb R^n$ 与非空闭凸集 $C\subseteq\mathbb R^n$。对每个 $x\in\mathbb R^n$，记 $P_C(x)$ 为 $x$ 在 $C$ 中的唯一最近点。定义残差映射
$$
R_C(x)=x-P_C(x).
$$
由第五十八章的最近点定理，闭性、凸性与非空性保证这两个映射对任意 $x$ 均有定义。记通常二范数为 $\|\cdot\|$，内积为 $\langle\cdot,\cdot\rangle$。

若 $x\in C$，则 $x$ 到集合的距离为零，所以 $P_C(x)=x$。因此 $P_C(P_C(x))=P_C(x)$ 对每个 $x$ 都成立，即该映射满足幂等关系。但该映射未必是第五十一章所讨论的线性幂等算子。例如在实直线上取 $C=[0,\infty)$，则
$$
P_C(t)=\max(t,0).
$$
$t=1$ 时投影为一而 $t=-1$ 时投影为零，故它不满足线性映射关于取负的性质。

对固定的 $x$ 与 $p=P_C(x)$，最近点的变分判据为
$$
\langle x-p,z-p\rangle\le0\qquad(z\in C). \tag{59.1}
$$
该变分不等式适用于任意比较点 $z$，但须属于同一凸集 $C$。

## 59.2 牢固非扩张性与平方范数不等式

**定理 59.1（牢固非扩张性）。** 对任意 $x,y\in\mathbb R^n$，有
$$
\|P_C(x)-P_C(y)\|^2
\le \langle P_C(x)-P_C(y),x-y\rangle .
\tag{59.2}
$$
特别地，
$$
\|P_C(x)-P_C(y)\|\le\|x-y\|,
$$
故投影的 Lipschitz 常数不超过一。

**证明。** 固定 $x,y$，记 $p=P_C(x),q=P_C(y)$。在 $x$ 的变分不等式中取比较点 $z=q$，在 $y$ 的变分不等式中取比较点 $z=p$，则
$$
\langle x-p,q-p\rangle\le0,\qquad
\langle y-q,p-q\rangle\le0 .
$$
将第一式中的差向量取负，再减去第二个内积，得到
$$
\langle (x-y)-(p-q),p-q\rangle\ge0,
$$
即 $\|p-q\|^2\le\langle p-q,x-y\rangle$。若 $p=q$，非扩张不等式显然成立；若 $p\ne q$，用 Cauchy–Schwarz 估计右侧不超过 $\|p-q\|\|x-y\|$，再除以正数 $\|p-q\|$ 即得所示界。$\square$

(59.2) 强于单纯的 $\|P_C(x)-P_C(y)\|\le\|x-y\|$，并给出投影差与输入差的内积下界。

**推论 59.2（投影与残差的平方范数不等式）。** 对任意 $x,y$，
$$
\|P_C(x)-P_C(y)\|^2+\|R_C(x)-R_C(y)\|^2
\le\|x-y\|^2 .
\tag{59.3}
$$
此外残差本身也满足
$$
\|R_C(x)-R_C(y)\|^2
\le \langle R_C(x)-R_C(y),x-y\rangle.
$$

**证明。** 设 $d=x-y$、$u=P_C(x)-P_C(y)$、$v=R_C(x)-R_C(y)$，于是 $d=u+v$。由定理 59.1，$\langle u,u+v\rangle\ge\|u\|^2$，所以 $\langle u,v\rangle\ge0$。展开平方，
$$
\|d\|^2=\|u\|^2+\|v\|^2+2\langle u,v\rangle
\ge\|u\|^2+\|v\|^2.
$$
又 $\langle v,d\rangle=\|v\|^2+\langle v,u\rangle\ge\|v\|^2$，得残差的牢固非扩张性。$\square$

因此残差也为非扩张映射。若 $C$ 是线性子空间，则投影与残差分别落在固定的两个正交子空间中，上式恒为等号，即正交分解的平方范数恒等式。但对一般凸集，两个差向量的内积可能严格为正。例如实线上的正半轴投影，取 $x=1,y=-1$，则 $d=2,u=1,v=1$，左侧为二，严格小于右侧的四。

## 59.3 距离函数的 Lipschitz 性与凸性

定义到集合的距离函数
$$
\delta_C(x)=\operatorname{dist}(x,C)=\|R_C(x)\|.
$$

**命题 59.3（距离的 Lipschitz 界与凸性）。** $\delta_C$ 为非负凸函数，且对任意 $x,y$ 有
$$
|\delta_C(x)-\delta_C(y)|\le\|x-y\|.
$$
这里“凸函数”指对任意 $x,y$ 与 $0\le t\le1$，其值满足
$$
\delta_C((1-t)x+ty)\le(1-t)\delta_C(x)+t\delta_C(y).
$$

**证明。** 由范数的反三角不等式与残差的非扩张性，
$$
|\delta_C(x)-\delta_C(y)|
=\bigl|\|R_C(x)\|-\|R_C(y)\|\bigr|
\le\|R_C(x)-R_C(y)\|\le\|x-y\|.
$$
为证凸性，记 $p=P_C(x),q=P_C(y)$，则 $z_t=(1-t)p+tq\in C$。由距离作为最小值的定义，
$$
\begin{aligned}
\delta_C((1-t)x+ty)
&\le \|(1-t)x+ty-z_t\|\\
&\le(1-t)\|x-p\|+t\|y-q\|\\
&=(1-t)\delta_C(x)+t\delta_C(y).
\end{aligned}
$$
第一步以 $z_t$ 作为比较点得到距离上界，第二步为三角不等式及非负数乘齐次性。$\square$

距离为零当且仅当 $x\in C$：若 $x\in C$ 显然为零；若距离为零，最近点 $p$ 已存在并满足 $\|x-p\|=0$，所以 $x=p\in C$。此处需要闭性；对于非闭集合，一个外部极限点可能距其为零。

## 59.4 平方距离函数的可微性与一阶估计

令
$$
D_C(x)=\frac12\delta_C(x)^2=\frac12\|x-P_C(x)\|^2.
$$
投影映射本身未必可微，但平方距离函数具有统一的一阶估计。

**定理 59.4（平方距离函数的全局一阶估计）。** 对任意 $x,y$，
$$
0\le D_C(y)-D_C(x)-\langle R_C(x),y-x\rangle
\le \frac12\|y-x\|^2.
\tag{59.4}
$$
因此 $D_C$ 在 $\mathbb R^n$ 中处处可微，且
$$
\nabla D_C(x)=R_C(x)=x-P_C(x).
$$
该梯度为非扩张映射，尤其连续。

**证明。** 固定 $x,y$，令 $p=P_C(x)$、$q=P_C(y)$、$h=y-x$、$r=x-p$。由于 $p\in C$，取 $p$ 为 $y$ 到 $C$ 的距离问题中的比较点，
$$
D_C(y)\le\tfrac12\|y-p\|^2
=\tfrac12\|r+h\|^2
=D_C(x)+\langle r,h\rangle+\tfrac12\|h\|^2.
$$
即得上界。

为证下界，记 $v=R_C(y)-R_C(x)$。有
$$
D_C(y)-D_C(x)=\langle r,v\rangle+\tfrac12\|v\|^2.
$$
又 $v=h-(q-p)$，且 (59.1) 给 $\langle r,q-p\rangle\le0$，所以
$$
\langle r,v\rangle=\langle r,h\rangle-\langle r,q-p\rangle\ge\langle r,h\rangle.
$$
加上非负平方项得到下界。令 $y=x+h$，则减去线性函数 $h\mapsto\langle r,h\rangle$ 后的误差绝对值不超过 $\|h\|^2/2$。除以 $\|h\|$ 可知差商误差趋于零，这表明函数 Fréchet 可微，导数由梯度 $r$ 表示。最后梯度的连续性由推论 59.2 中残差映射的非扩张性得到。$\square$

平方距离也是凸函数：由命题 59.3，$\delta_C$ 非负且凸；对任意非负数 $a,b$，由平方函数的凸性可得 $((1-t)a+tb)^2\le(1-t)a^2+tb^2$，将这两条不等式合并即得 $D_C$ 凸。式 (59.4) 左侧给出的切平面下界亦与凸性一致。

## 59.5 闭球与闭半空间的投影

**例 59.5（闭球）。** 设 $C=\{z:\|z\|\le R\}$，其中 $R>0$。若 $\|x\|\le R$，最近点是 $x$。若 $\|x\|>R$，取 $p=Rx/\|x\|$。对每个 $z\in C$，
$$
\langle x-p,z-p\rangle
=(\|x\|-R)\left(\left\langle \frac{x}{\|x\|},z\right\rangle-R\right)\le0
$$
由 Cauchy–Schwarz 与 $\|z\|\le R$ 成立。故该点为最近点，得到
$$
P_C(x)=\begin{cases}x,&\|x\|\le R,\\Rx/\|x\|,&\|x\|>R.\end{cases}
$$
距离为 $\max(\|x\|-R,0)$。当 $n\ge1$ 时，取任意单位向量 $e$，考察球面点 $Re$ 沿径向的变化：$P_C((R+t)e)=(R+t)e$ 对 $-R<t<0$ 成立，而 $P_C((R+t)e)=Re$ 对 $t>0$ 成立。相应方向的左、右差商分别为 $e$ 与零，故在 $Re$ 处不可微。这个投影也不是线性映射，因为它在零点邻域为恒等，而在球外不等于恒等映射。

**例 59.6（闭半空间）。** 给定非零 $a\in\mathbb R^n$ 及实数 $b$，令 $C=\{z:\langle a,z\rangle\le b\}$。若 $x\in C$，投影为 $x$。若 $\langle a,x\rangle>b$，取
$$
p=x-\frac{\langle a,x\rangle-b}{\|a\|^2}a.
$$
它满足 $\langle a,p\rangle=b$，且对任意 $z\in C$，有
$$
\langle x-p,z-p\rangle
=\frac{\langle a,x\rangle-b}{\|a\|^2}(\langle a,z\rangle-b)\le0.
$$
由最近点判据，该 $p$ 为最近点。两种情况可合并为
$$
P_C(x)=x-\frac{\max(\langle a,x\rangle-b,0)}{\|a\|^2}a.
$$

## 习题

<div data-mb-exercise="ch59-ex01">

**59.1** 取 $C=[0,\infty)\subseteq\mathbb R$，$x=-3,y=2$。求两个投影、两个残差及式 (59.2)、(59.3) 的两侧，判断等号是否成立。

</div>

<div data-mb-exercise="ch59-ex02">

**59.2** 在 $\mathbb R^2$ 取闭球 $C=\{z:\|z\|\le2\}$。分别计算 $(3,4)$、$(0,1)$ 的投影和残差，再直接核对它们的投影差与输入差之间的范数不等式。

</div>

<div data-mb-exercise="ch59-ex03">

**59.3** 令 $C=\{(u,v):u+2v\le4\}$。求点 $(4,2)$ 投影到 $C$ 的点、残差以及距离，并验证投影点满足半空间的边界方程。

</div>

<div data-mb-exercise="ch59-ex04">

**59.4** 取 $C=[0,1]$，说明投影 $P_C(t)$ 的分段表达，写出平方距离 $D_C(t)$，计算三个开区间上的导数并核对端点处导数与 $t-P_C(t)$ 都相符。

</div>

<div data-mb-exercise="ch59-ex05">

**59.5** 在 $\mathbb R^2$ 中取 $C=\{(u,v):v\ge0\}$，$x=(1,-2)$、$y=(3,-1)$。计算 $D_C(x),D_C(y)$ 与 $\nabla D_C(x)$，直接核对式 (59.4) 的两个界。

</div>
