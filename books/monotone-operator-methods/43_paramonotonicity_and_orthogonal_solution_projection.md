# 第四十三章　为什么某些原解与对偶解可以任意配对，以及最近不动点如何分解

上一章以原对偶解对 $\mathcal S$ 描述全部 Douglas–Rachford 不动点，但一般 $\mathcal S$ 并不等于原解集和对偶解集的笛卡尔积。本章引入一种强化单调性的图性质。它不要求严格单调，也适用于闭凸函数的次微分，却能保证在单调内积为零时交换图中的坐标，恰好帮助我们从已配好的解对构造任意交叉解对。相应不动点空间的最佳逼近也可以精确地拆成两个较简单的正交投影。

## 43.1　单调等号什么时候能交换两对图元素

称单调算子 $A$ 为**参数单调的**（paramonotone），若任意 $(x,u),(y,v)\in\operatorname{gra}A$ 在满足
$$
 \langle x-y,u-v\rangle=0
$$
时，亦有 $(x,v),(y,u)\in\operatorname{gra}A$。这个性质只额外规定单调不等式的等号情形；若内积严格正，不限制交换图元素。

例如严格单调的算子必满足该性质，因为内积为零时 $x=y$，交换不过是已有两对。零算子也满足，虽然它在每两个不同点之间的单调内积都为零。

**引理 43.1（次微分的参数单调性）。** 对实 Hilbert 空间上的 proper 凸函数 $f:H\to(-\infty,+\infty]$，其次微分 $\partial f$ 参数单调。

**证明。** 若 $u\in\partial f(x)$、$v\in\partial f(y)$，则 $f(x),f(y)$ 有限，而次梯度不等式给
$$
 f(y)\ge f(x)+\langle u,y-x\rangle,\quad
 f(x)\ge f(y)+\langle v,x-y\rangle .
$$
两个不等式的非负松弛量相加等于 $\langle x-y,u-v\rangle$。在单调内积为零的假设下两个松弛量均为零。特别地，$f(y)=f(x)+\langle u,y-x\rangle$。对任意 $z\in H$，原次梯度不等式
$f(z)\ge f(x)+\langle u,z-x\rangle$ 可借此改写成
$f(z)\ge f(y)+\langle u,z-y\rangle$。因此 $u\in\partial f(y)$；同理 $v\in\partial f(x)$。证毕。

尤其对于非空闭凸集 $C$，其指标函数 $\iota_C$ 的次微分为法锥 $N_C$，因此法锥也满足该性质。本章后续讨论最大单调算子的情形，若由次微分产生最大单调算子，可另外要求 $f$ 下半连续；引理本身并未使用这一点。

## 43.2　任意交叉配对定理

沿用上一章的原解集 $Z$、对偶解集 $K$ 和配对集合 $\mathcal S$。假设 $A,B$ 都最大单调且参数单调，并且 $\mathcal S\ne\varnothing$。

**定理 43.2（解对的笛卡尔积）。** 在上述条件下，
$$
 \mathcal S=Z\times K .
 \tag{43.1}
$$
而且对任意 $x,y\in Z$、$u,v\in K$，均有
$$
 \langle x-y,u-v\rangle=0 .
 \tag{43.2}
$$

**证明。** 由投影定义总有 $\mathcal S\subset Z\times K$。取任意 $x\in Z,u\in K$，存在 $v$ 使 $(x,v)\in\mathcal S$，又存在 $y$ 使 $(y,u)\in\mathcal S$。由引理42.2，$\langle x-y,v-u\rangle=0$。对 $A$ 应用参数单调性，得 $u\in Ax$；对 $B$ 的图元素 $(x,-v),(y,-u)$ 应用同一性质，得 $-u\in Bx$。因此 $(x,u)\in\mathcal S$，证明 (43.1)。由 (43.1)，任意给定的 $(x,u),(y,v)$ 都是解对，所以引理42.2 直接给 (43.2)。证毕。

注意假设确实比单调性强。上一章的九十度旋转 $S$ 单调却不参数单调，因为对 $(0,0)$ 和 $(x,Sx)$（$x\ne0$），虽内积为零，交换后 $(0,Sx)$ 不可能属于单值算子 $S$ 的图。

## 43.3　不动点空间的正交仿射结构

选择一对基准解 $x_0\in Z,u_0\in K$，定义两个闭线性子空间
$$
 E=\overline{\operatorname{span}}(Z-Z),\qquad
 F=\overline{\operatorname{span}}(K-K).
$$
由 (43.2) 及内积连续性，$E\perp F$。并且 $Z\subset x_0+E$，$K\subset u_0+F$。由定理42.1 和 (43.1)，
$$
 M=\operatorname{Fix}T=Z+\gamma K
   =(x_0+\gamma u_0)+(Z-x_0)+\gamma(K-u_0).
 \tag{43.3}
$$
其中两组变化量分别在两个正交子空间中。

**引理 43.3（两个解集闭且凸）。** 在定理43.2 的假设下，$Z,K$ 都是非空闭凸集。

**证明。** 上一章证明 $M$ 闭凸。用 (43.3) 及 $E\perp F$，正交投影到底层线性空间给出
$$
 P_E(M-x_0-\gamma u_0)=Z-x_0,\qquad
 P_F(M-x_0-\gamma u_0)=\gamma(K-u_0).
$$
因此两集合凸，由线性投影保持凸性。但闭集的线性像一般不闭，还需单独论证闭性。若 $x_n\in Z$ 且 $x_n\to x$，则 $x\in x_0+E$，并且 $x_n+\gamma u_0\in M$。由闭性，$x+\gamma u_0\in M$，于是存在 $x'\in Z,u'\in K$ 满足 $x+\gamma u_0=x'+\gamma u'$。因此 $x-x'=\gamma(u'-u_0)$ 同时在 $E$ 和 $F$ 中，两者交集为 $\{0\}$，所以 $x=x'\in Z$。同理，若 $u_n\in K$、$u_n\to u$，使用 $x_0+\gamma u_n\in M$，交换两个子空间的角色得 $u\in K$。证毕。

因此以下所有投影均存在且唯一；由于仍在 Hilbert 空间中，并不需要有限维紧性。

## 43.4　从任意初值到最近不动点的投影

**定理 43.4（最近不动点的正交分解）。** 在上述条件下，任意 $z\in H$ 满足
$$
 P_M z=P_Z(z-\gamma u_0)
          +\gamma P_K\bigl((z-x_0)/\gamma\bigr).
 \tag{43.4}
$$
右侧任意选取 $x_0\in Z,u_0\in K$ 均给同一个结果，并且最近不动点对应的原对偶解对恰分别是右边的两个投影（第二个未经 $\gamma$ 缩放）。

**证明。** 设 $w=z-x_0-\gamma u_0$，将其正交分解为
$w=w_E+w_F+w_\perp$，其中 $w_E\in E,w_F\in F$，$w_\perp\in(E+F)^\perp$。由于 $E,F$ 正交且各自闭，和空间也闭（Cauchy 序列的两个正交分量均 Cauchy），故此分解可用。对任意 $(x,u)\in Z\times K$，
$$
 \begin{aligned}
 \|z-x-\gamma u\|^2
 &=\|w_E-(x-x_0)\|^2\\
 &\quad{}+\|w_F-\gamma(u-u_0)\|^2+\|w_\perp\|^2 .
 \end{aligned}
 \tag{43.5}
$$
第一项仅依赖 $x$，第二项仅依赖 $u$，两组可任意取值由 (43.1) 保证，故独立最小化即可。因为
$$
 \|z-\gamma u_0-x\|^2
 =\|w_E-(x-x_0)\|^2+\|w_F\|^2+\|w_\perp\|^2,
$$
第一项的唯一最小者就是 $x^*=P_Z(z-\gamma u_0)$；同理，乘适当 $\gamma^2$，第二项的唯一最小者为 $u^*=P_K((z-x_0)/\gamma)$。由 (43.3)，$x^*+\gamma u^*$ 是 $M$ 中唯一最近点，得到 (43.4)。最后由定理42.1 的双射，其配对恰为 $(x^*,u^*)$。证毕。

特别地，改变 $u_0$ 时差值在 $F$，与 $Z$ 的全部差值正交，所以 $P_Z(z-\gamma u_0)$ 不变；改变 $x_0$ 对 $P_K$ 也同理。这个公式不声称任意非扩张迭代自动趋向最近不动点，它先描述的是目标集合的投影几何。选择会强收敛到该投影的迭代需要额外的算法定理，例如前面关于 Halpern 锚定的结果。

## 习题

<div data-mb-exercise="ch43-ex01">

**练习 43.1。** 对非空闭凸集 $C$，用法锥定义直接证明 $N_C$ 参数单调，而不仅仅引用引理43.1。

</div>

<div data-mb-exercise="ch43-ex02">

**练习 43.2。** 若 $A=N_U,B=N_U$，其中 $U\subset H$ 为闭线性子空间，求原解集 $Z$、对偶解集 $K$、不动点集 $M$，核对 (43.4)。

</div>

<div data-mb-exercise="ch43-ex03">

**练习 43.3。** 在 $H=\mathbb R$，取 $A=N_{[0,+\infty)}$、$B=N_{(-\infty,0]}$，求 $Z,K,M$ 并给出任意 $z$ 的最近不动点。

</div>

<div data-mb-exercise="ch43-ex04">

**练习 43.4。** 在定理43.4 的条件下，若 $z=x_0+\gamma u_0+e+f+h$，$e\in E,f\in F,h\perp E+F$，证明最近不动点不随 $h$ 改变。

</div>

<div data-mb-exercise="ch43-ex05">

**练习 43.5。** 若原解集 $Z$ 与对偶解集 $K$ 都只有一个元素，并至少存在一对解，说明为什么不动点唯一（即使不假设参数单调性）。

</div>
