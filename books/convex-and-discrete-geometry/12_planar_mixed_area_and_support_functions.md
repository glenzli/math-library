# 第十二章　平面混合面积：换一种外层，读出另一种系数

第十一章给凸体包上一层均匀厚度，观察面积在厚度刚开始增长时的变化。这相当于给原图形加一个小圆盘。若外层的标尺是一张长方形或一条线段，增加的面积依旧能算，只是不同外法线方向不再花费相同的厚度。在平面里，支撑函数把 Minkowski 加法变成普通加法，面积则恰是一份二次型；两者相乘产生的中间系数就是混合面积。

## 12.1 用法向角度画出边界

写 $n_\theta=(\cos\theta,\sin\theta)$、$\tau_\theta=(-\sin\theta,\cos\theta)$。对非空紧凸集 $K\subset\mathbb R^2$，记 $h_K(\theta)=\max_{x\in K}x\cdot n_\theta$，取 $2\pi$ 周期。$A(K)$ 表示二维面积，允许 $K$ 退化为点或线段。由第四章，
$$
h_{K+L}=h_K+h_L,\qquad h_{tK}=t h_K\quad(t\ge0),
$$
平移 $K$ 则只在支撑函数上加一项 $a\cdot n_\theta$。

**引理 12.1（法向坐标与面积）。** 对可微的支撑函数 $h_K$，外法向为 $n_\theta$ 的支撑点唯一，为
$$
x(\theta)=h_K(\theta)n_\theta+h_K'(\theta)\tau_\theta.
\tag{12.1}
$$
若 $h_K$ 两次连续可微，则 $\rho_K=h_K+h_K''\ge0$。反过来，任一 $C^2$ 周期函数 $h$ 若满足 $h+h''>0$，就是某个有内部的紧凸集的支撑函数，并且其边界由 (12.1) 正向参数化，面积为
$$
A(K)=\frac12\int_0^{2\pi}h(\theta)(h(\theta)+h''(\theta))\,\mathrm d\theta
 =\frac12\int_0^{2\pi}\bigl(h^2-(h')^2\bigr)\,\mathrm d\theta .
\tag{12.2}
$$

**证明。** 给定一个支撑点 $x$，它有 $x\cdot n_\theta=h_K(\theta)$，而对任意小 $t$，
$$
h_K(\theta+t)\ge x\cdot n_{\theta+t}
=h_K(\theta)\cos t+(x\cdot\tau_\theta)\sin t.
$$
在 $t=0$ 取等，若支撑函数可微，则两边的一阶导数相同，给 $x\cdot\tau_\theta=h_K'$，故 $x$ 唯一且由 (12.1) 给出。若可二次微分，同一个最小值比较给 $h_K''(\theta)\ge-h_K(\theta)$。

反过来给定 $h$，按 (12.1) 定义 $x(\theta)$。利用 $n_\theta'=\tau_\theta$、$\tau_\theta'=-n_\theta$，求导得 $x'(\theta)=(h+h'')(\theta)\tau_\theta$。固定 $\theta_0$，函数 $x(\theta)\cdot n_{\theta_0}$ 的导数为 $(h+h'')(\theta)\sin(\theta_0-\theta)$：在从 $\theta_0-\pi$ 到 $\theta_0$ 时上升，在其后半圈下降。故恰在 $\theta_0$ 取得最大值 $h(\theta_0)$。取整条曲线的凸包，支撑函数就是 $h$；曲线不可能落在直线中，因为有处处非零且变化的切向，故凸包有内部。每个方向的暴露面仅一个点，任一边界点都有支撑线，所以边界正是这条曲线。由最大点的唯一性，曲线除了周期首尾重合外没有自交；前进方向为正倍数的 $\tau_\theta$，左侧朝凸体内部，是逆时针。Green 公式给 $A(K)=\tfrac12\int\det(x,x')$，代入即得首式，再按周期分部积分得末式。

## 12.2 尖角和线段仍可放进同一个二次型

**引理 12.2（平滑逼近与弱导数公式）。** 对任意非空紧凸集 $K$，其支撑函数是 Lipschitz 的，因此属于周期 Sobolev 空间 $H^1$。式 (12.2) 的末式对它仍成立，其中 $h'$ 按几乎处处存在的导数理解。

**证明。** 取 $K$ 在半径 $R$ 的某个以原点为心的球中。两个角方向的支撑读数之差至多 $R|n_{\theta_1}-n_{\theta_2}|$，故 Lipschitz。让 $\varphi_\varepsilon$ 是非负、全积分为一、支撑向 $0$ 缩小的圆周平滑核。$\varphi_\varepsilon*h_K$ 是许多旋转后的支撑函数的加权平均。具体地，用非负权重（总和 $1$）的 Riemann 和在角度上一致近似这个平均；每份和是相应旋转凸集的 Minkowski 平均的支撑函数。所有这些凸集都落在同一界内，一致极限仍是一份支撑函数：将所有方向的极限支撑半空间求交，对每个给定方向，从原来各近似体中的极大点取收敛子列，即得到位于该交集并达到极限支撑值的点。再加 $\varepsilon$ 等于加一个 $\varepsilon$ 圆盘。由引理 12.1 的非负条件，所得 $h_\varepsilon$ 满足 $h_\varepsilon+h_\varepsilon''\ge\varepsilon$，故可用 (12.2)。

卷积逼近给 $h_\varepsilon\to h_K$ 一致，且 $(h_\varepsilon)'=\varphi_\varepsilon*h_K'\to h_K'$ 于 $L^2$；后一项可由 $L^2$ 中平移连续性及核集中在零附近得到。因此右边积分趋于所需值。左边面积也连续：令支撑误差为 $\delta$，有 $K_\varepsilon\subset K+\delta B_2$，上界面积在 $\delta\downarrow0$ 时回到 $A(K)$。若 $K$ 有内切球 $a+rB_2\subset K$，则将 $K$ 以 $a$ 为心缩放为比例 $1-\delta/r$，其支撑值比 $h_K$ 至少小 $\delta$，所以这个缩小体包含在 $K_\varepsilon$ 内，给出趋于原面积的下界。若 $K$ 退化，原面积为零，只需上界。这样即得对一般 $K$ 的式 (12.2)。

## 12.3 一种可相加的交叉面积

**定理 12.3（平面混合面积）。** 对非空紧凸集 $K,L$，存在一个对称数 $V(K,L)$，使
$$
A(K+tL)=A(K)+2tV(K,L)+t^2 A(L),\qquad t\ge0,
\tag{12.3}
$$
且
$$
V(K,L)=\frac12\int_0^{2\pi}\left(h_Kh_L-h_K'h_L'\right)\,\mathrm d\theta.
\tag{12.4}
$$
$V$ 在每个位置对 Minkowski 加法可加、对非负倍数一阶齐次、对平移不变，且在每个位置关于包含单调。若两支撑函数都光滑，也可将被积式写成 $h_L(h_K+h_K'')$。此外
$$
V(K,L)\ \ge\ \sqrt{A(K)A(L)} .
\tag{12.5}
$$

**证明。** 把 $h_K+t h_L$ 代入 (12.2) 上一节证明的末式，展开得到 (12.3)–(12.4)，对称和加法性也随之得到。平移任一凸集只平移整份 Minkowski 和，所以不改面积多项式，给平移不变。若 $L\subset L'$，则 $A(K+tL)\le A(K+tL')$ 对 $t\ge0$ 成立，且 $t=0$ 相等。右导数比较给 $2V(K,L)\le2V(K,L')$；另一变量用对称性。光滑时按周期分部积分给替代表达式。最后由第十章 Brunn–Minkowski，
$$
A(K+tL)\ge\bigl(\sqrt{A(K)}+t\sqrt{A(L)}\bigr)^2 ;
$$
与 (12.3) 比较任一 $t>0$ 即得 (12.5)，也包括退化情形。若 $L=a+sK$、$s>0$，则齐次性及 $V(K,K)=A(K)$ 给等号。对两个有内部的凸体，下一章再证明这是唯一的等号方式。

**例题 12.4（绕一圈的平均读数）。** 当 $L$ 是单位圆盘 $B_2$，其支撑函数为 $1$，故
$$
2V(K,B_2)=\int_0^{2\pi} h_K(\theta)\,\mathrm d\theta.
$$
它就是第十一章的平行面积一阶系数。即使原点不在 $K$ 内，有些方向支撑值为负，积分也不随平移改变：平移只加一个正弦余弦的一次波，而这两项绕一圈的积分都为零。下一章会把这个总量拆成各外法向对面积增长的贡献。

关于一般维数的混合体积和支撑函数，见 [Schneider，*Convex Bodies: The Brunn–Minkowski Theory*](https://doi.org/10.1017/CBO9781139003858)。本章的二次型是平面独有的直接计算。

## 习题

[查看本章题解](SOLUTIONS.md#第十二章)

<div data-mb-exercise="ch12-ex01">

**练习 12.1。** 取 $h=R+\varepsilon\cos(m\theta)$，$R>0$、整数 $m\ge2$。给一个保证它是光滑严格凸体支撑函数的关于 $\varepsilon$ 的条件，并计算面积。若改用 $m=1$，为何面积不变？

</div>

<div data-mb-exercise="ch12-ex02">

**练习 12.2。** 两个轴向矩形的边长分别是 $(a,b)$、$(c,d)$，各边长为正。直接展开 Minkowski 和的面积求 $V$，再用具体表达式证明 (12.5)，并判断等号。

</div>

<div data-mb-exercise="ch12-ex03">

**练习 12.3。** 两条线段的长度为 $a,b>0$，方向夹角为 $\gamma$。求其混合面积，同时解释同向线段和两个点的情形。有正混合面积时，为什么这不与两原面积为零矛盾？

</div>

<div data-mb-exercise="ch12-ex04">

**练习 12.4。** 不借 Minkowski 和的几何平移性质，直接用 (12.4) 证明在一份支撑函数上加 $s\cos\theta+t\sin\theta$ 不改变混合面积。该结论对非光滑凸体为何仍成立？

</div>

<div data-mb-exercise="ch12-ex05">

**练习 12.5。** 证明当 $K$ 的支撑函数光滑且 $h_K+h_K''>0$ 时，若 $L$ 真包含于 $L'$，则 $V(K,L)<V(K,L')$。若允许 $K$ 是线段，找一个真包含却取等的例子。

</div>
