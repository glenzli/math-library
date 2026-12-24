# 第三十二章　在一族射影直线上，怎样把两块层重新粘起来

射影直线上的两个基本线丛可以重建整条直线上的相干层。如果直线不是单独出现，而是沿一个底空间组成一族，基底更换后再去逐根挑选坐标，原来的两块未必会按同样方式粘合。本章把“两条线相同”写成相对积里一条全局的对角方程，从而让两块层一起随底空间变化。推回去之后会出现一份由底层拉回的三角；另一个方向的态射消失，则来自纤维上线丛 $\mathcal O(-1)$ 的上下同调都为零。

## 32.1　约定用子线而不是商线

设 $Y$ 是域 $k$ 上的光滑射影簇，$\mathcal V$ 为秩二向量丛。令 $p:X=\mathbf P_Y(\mathcal V)\to Y$ 参数化纤维中的一维**子空间**。记 $\mathcal L=\mathcal O_X(-1)$ 为万有子线丛，$\mathcal Q=p^*\mathcal V/\mathcal L$。行列式式子给
$$
\mathcal Q^\vee=\mathcal L\otimes p^*(\det\mathcal V)^\vee .
\tag{32.1}
$$
若误用一维商的约定，下文对称幂的对偶和这个行列式因子都会倒置。

**引理 32.1。** 对 $b\ge0$，
$$
p_*\mathcal O_X(b)=\operatorname{Sym}^b(\mathcal V^\vee),
\qquad R^q p_*\mathcal O_X(b)=0\quad(q>0);
\qquad Rp_*\mathcal L=0 .
\tag{32.2}
$$

**证明。** 在底空间的一张平凡化仿射开集 $\operatorname{Spec}R$ 上，用两个标准仿射图覆盖 $\mathbf P^1_R$。其 Čech 复形可按总次数为 $b$ 的齐次 Laurent 单项式拆开。第一张图允许 $X_0$ 的负幂，第二张图允许 $X_1$ 的负幂；唯一的高次交叠允许两者都取负幂。共同出现于两张图的单项式，两指数皆非负，给零次截面的基。两个指数均为负的项才可能不在两张图像的和中，给一次上同调的基；当 $b\ge-1$ 时没有这类项。覆盖只有两张图，且各图及交叠对准相干层无环，因此更高次无群。零次 $b\ge0$ 的齐次多项式在更换 $\mathcal V$ 的局部基时按 $\operatorname{Sym}^b(\mathcal V^\vee)$ 过渡，故局部计算粘合为 (32.2)。$\square$

## 32.2　相对对角线给出重建三角

记 $Z=X\times_Y X$，两投影为 $\pi_1,\pi_2$。在 $Z$ 上的自然复合
$$
\pi_1^*\mathcal L\longrightarrow (p\circ\pi_1)^*\mathcal V
\longrightarrow\pi_2^*\mathcal Q
$$
是一条线丛 $\pi_1^*\mathcal L^\vee\otimes\pi_2^*\mathcal Q$ 的截面。它为零恰在两条子线相同时成立。更强地，它给相对对角线的方案结构：在两条线都有同一个坐标分量非零的图上，方程为 $x-y$，即两份仿射坐标相等；此式在基环 $R$ 任意时也不为零因子。对角线外截面根据所在开图局部可逆。于是有
$$
0\longrightarrow\pi_1^*\mathcal L\otimes\pi_2^*\mathcal Q^\vee
 \longrightarrow\mathcal O_Z\longrightarrow\mathcal O_\Delta\longrightarrow0 .
\tag{32.3}
$$
同样的方程对 $\pi_1^*F$ 也正则：在上述图上若第一份层由 $M$ 表示，第二变量加入后，$y-x$ 在 $M[y]$ 上乘法单射，其余核就是把 $y$ 代成 $x$ 后的 $M$。这不要求 $F$ 是平坦层。于是张量后右端恰为 $\Delta_*F$，在有界复形上也给相应的三角。

**定理 32.2（秩二射影丛公式）。** 对 $F\in D^b_{\mathrm{coh}}(X)$，有自然三角
$$
\mathcal Q^\vee\otimes p^* Rp_*(F\otimes\mathcal L)
\longrightarrow p^* Rp_*F
\longrightarrow F\longrightarrow
 \bigl(\mathcal Q^\vee\otimes p^* Rp_*(F\otimes\mathcal L)\bigr)[1].
\tag{32.4}
$$
而且有半正交分解
$$
D^b_{\mathrm{coh}}(X)
=\big\langle \mathcal L\otimes p^*D^b_{\mathrm{coh}}(Y),\
                       p^*D^b_{\mathrm{coh}}(Y)\big\rangle .
\tag{32.5}
$$
此处两块分别由全忠实函子给出，后者到前者在每个移位的态射都为零，且两块能用有限三角生成整个范畴。

**证明。** 将 (32.3) 的三角施以 $R\pi_{2*}$。由 $p$ 平坦及[平坦基变换](18_flat_base_change_and_principal_fiber_sequence.md)，$R\pi_{2*}\pi_1^*G=p^*Rp_*G$；在底空间仿射图上也可直接将两张纤维图的 Čech 复形与平坦的第二因子作张量。张量第二因子线丛由投影公式移出，最后因 $\pi_2\circ\Delta=\mathrm{id}_X$ 得 $F$。这证明 (32.4)。所用 $Rp_*$ 确落在有界相干范畴：射影态射的直像相干性给相干性，而局部两张仿射图给有限的上同调次数；在光滑 $Y$ 上，这些有界相干对象也都是完美复形。投影公式对这类底对象可用局部有限自由复形检验。

对同一块内两份底对象 $U,W$，用伴随和 $Rp_*\mathcal O_X=\mathcal O_Y$，得到
$$
\operatorname{RHom}_X(p^*U,p^*W)=\operatorname{RHom}_Y(U,W).
$$
两边同时张量 $\mathcal L$ 不改这一结论。从第二块到第一块时，同样的伴随读出 $Rp_*\mathcal L=0$，故所有移位的态射消失。最后 (32.4) 的第一项由 (32.1) 属于第一块，第二项属于第二块，旋转三角把它写成后者到 $F$ 再到第一块移位的三角。这证明生成；并不宣称 $F$ 是两块的直和。$\square$

整体张量 $\mathcal O_X(1)$ 后，也可把两块写成 $\langle p^*D^b_{\mathrm{coh}}(Y),\,\mathcal O_X(1)\otimes p^*D^b_{\mathrm{coh}}(Y)\rangle$。例如 $F=\mathcal O_X(1)$ 时，(32.4) 的两项分别为 $\mathcal Q^\vee$、$p^*\mathcal V^\vee$，得到对偶万有短正合列。一般秩射影丛的分解可参看 [Orlov 的原论文](https://www.mathnet.ru/php/archive.phtml?jrnid=im&option_lang=eng&paperid=929&wshow=paper)；此处只用一个相对对角方程直接证明了秩二版本。

## 习题

[查看本章题解](SOLUTIONS.md#第三十二章)

<div data-mb-exercise="ch32-ex01">

**练习 32.1。** 在同一底仿射图上，若两条线的坐标分别是 $[1:x]$ 和 $[y:1]$，写出相对对角方程、商环和它在 $M[x,y]$ 上的正则性（$M$ 为任意基环模）。

</div>

<div data-mb-exercise="ch32-ex02">

**练习 32.2。** 由两图 Čech 写出 $\mathcal O_X(2)$ 的三个局部零次基，说明其随底丛换基时怎样粘成 $\operatorname{Sym}^2(\mathcal V^\vee)$。再解释同一计算为何使 $\mathcal O_X(-1)$ 的两个上同调都消失。

</div>

<div data-mb-exercise="ch32-ex03">

**练习 32.3。** 以 $F=\mathcal O_X(1)$ 代入 (32.4)，说明第二个箭头为何是逐点对所选子线求限制。在 $[1:x]$ 图上写出这条箭头和核。

</div>

<div data-mb-exercise="ch32-ex04">

**练习 32.4。** 对底空间的向量丛 $U,W$，计算从 $\mathcal L\otimes p^*U$ 指向 $p^*W$ 的派生态射复形。若 $Y$ 是一点且 $U=W=k$，比较反方向。

</div>

<div data-mb-exercise="ch32-ex05">

**练习 32.5。** 对一个 $k$ 有理底点 $y$，取 $F$ 为纤维 $X_y$ 的 $\mathcal O_{X_y}(1)$ 在 $X$ 上的闭嵌入直像。算出 (32.4) 的两项及其意义，说明该重建没有把只支撑在纤维上的层扩散到整族。

</div>
