# 第十四章　Alexandrov 角与距离的第一变分

站在树的一条枝上，向远处不同的两根枝走，起初可能同走一段路；但若已站在分叉点，任选两根枝就会立即离开彼此。这样的位置不一定有向量坐标，仍可在每条路上各取一点，用三条距离画出欧氏比较三角形。关键是把取点推回起点时，角度是否越来越稳定。这一极限不只给一个角度，还能读出往前跨一步时，离另一个固定点的距离会以多快的速度增减。

## 14.1　欧氏比较角与 Alexandrov 角

设 $X$ 为 $\operatorname{CAT}(0)$ 空间，$p\in X$。令 $\gamma,\eta$ 是从 $p$ 出发的非平凡单位速测地段（只需定义到某个正长度）。对两段上的正参数 $s,t$，记 $\bar\alpha(s,t)$ 为边长 $s,t,d(\gamma(s),\eta(t))$ 的欧氏比较三角形中、长度 $s,t$ 两边之间的角。退化三角形仍按余弦式定义：
$$
\cos\bar\alpha(s,t)=\frac{s^2+t^2-d(\gamma(s),\eta(t))^2}{2st}.
\tag{14.1}
$$

**命题 14.1（比较角单调与角的存在）。** 当 $s,t$ 各自增大时，$\bar\alpha(s,t)$ 不减。于是联合极限
$$
\angle_p(\gamma,\eta)=\lim_{s,t\downarrow0}\bar\alpha(s,t)
=\inf_{s,t>0}\bar\alpha(s,t)
$$
存在，称为两测地段的 **Alexandrov 角**；缩短两测地段不会改变它。

**证明。** 取 $s\le S,\ t\le T$，在以 $p,\gamma(S),\eta(T)$ 为顶点的比较三角形里，沿两边截取距对应顶点为 $s,t$ 的点。两欧氏点之间的距离由角 $\bar\alpha(S,T)$ 经余弦定理算出。由 $\operatorname{CAT}(0)$ 比较，$d(\gamma(s),\eta(t))$ 至多为这个值，因此（14.1）给出 $\bar\alpha(s,t)\le\bar\alpha(S,T)$。给定比下确界稍大的一个值，可先找到对应参数，再让两参数各缩到其下；于是联合极限等于下确界，并不需要固定两参数的比。$\square$

若 $a,b>0$ 是两条路上各自的放大长度，上式特别给出
$$
\lim_{\epsilon\downarrow0}
\frac{d(\gamma(\epsilon a),\eta(\epsilon b))^2}{\epsilon^2}
=a^2+b^2-2ab\cos\angle_p(\gamma,\eta).
\tag{14.2}
$$
若其中一个长度为零，将那个点取为 $p$，同一式子去掉乘积项即可。注意角比较的是射出时的行为，不是两条测地段全程的夹角；即使取出很远的两个端点，它们的比较角也只能给出极限角的上界。

## 14.2　Alexandrov 角的三角不等式

**命题 14.2。** 对从 $p$ 出发的三个方向 $\gamma,\eta,\zeta$，有
$$
\angle_p(\gamma,\zeta)\le\angle_p(\gamma,\eta)+\angle_p(\eta,\zeta).
$$

**证明。** 记右边两角为 $\alpha,\beta$，左边为 $\omega$。若 $\alpha+\beta\ge\pi$，结论由 $\omega\le\pi$ 得出；若两角都为零，取三个同尺度的单位速点，由（14.2）和距离三角不等式直接得 $\omega=0$。

其余情形 $\alpha+\beta<\pi$。在欧氏平面画角为 $-\alpha$ 和 $\beta$ 的两条单位向量，端点连线与中间的正水平射线交于一个点，记其距原点为 $r$。这个数为
$$
r=\frac{\sin(\alpha+\beta)}{\sin\alpha+\sin\beta}>0;
$$
一侧角为零时 $r=1$，交点就是那侧端点。现在在 $X$ 中比较 $\gamma(\epsilon),\eta(\epsilon r),\zeta(\epsilon)$。三角不等式除以 $\epsilon$ 后取极限，利用（14.2），左边为 $2\sin(\omega/2)$，右边恰是欧氏图中端点到交点的两段长度之和，也就是 $2\sin((\alpha+\beta)/2)$。半角正弦在这里递增，给出所需不等式。$\square$

因此角为零是一个等价关系。它比「两条段开始有一段完全重合」更一般；以下只使用角定义本身，不假设零角就有一截公共路径。

## 14.3　距离的第一变分公式

**定理 14.3（第一变分）。** 给 $q\ne p$，令 $\eta$ 是由 $p$ 到 $q$ 的单位速段，并记 $\alpha=\angle_p(\gamma,\eta)$。则
$$
\lim_{s\downarrow0}\frac{d(\gamma(s),q)-d(p,q)}{s}=-\cos\alpha .
\tag{14.3}
$$

**证明。** 设 $T=d(p,q)$，对固定 $0<t\le T$，由命题 14.1 有 $\alpha_t=\lim_{s\downarrow0}\bar\alpha(s,t)$。又当 $t\downarrow0$ 时 $\alpha_t\downarrow\alpha$，因为依次取两参数的下确界恰是联合下确界。将（14.1）移项，平方差除以两距离的和，给
$$
\lim_{s\downarrow0}\frac{d(\gamma(s),\eta(t))-t}{s}
=\lim_{s\downarrow0}\frac{s-2t\cos\bar\alpha(s,t)}{d(\gamma(s),\eta(t))+t}
=-\cos\alpha_t.
$$
对 $t=T$，这先说明左边（14.3）的极限存在且等于 $-\cos\alpha_T$，因此至少为 $-\cos\alpha$。另一方面，对任意较内部的 $t$，三角不等式给
$d(\gamma(s),q)-T\le d(\gamma(s),\eta(t))-t$，故极限至多为 $-\cos\alpha_t$。再令 $t\downarrow0$，得到反向界。$\square$

**推论 14.4（最近点的角判据）。** 设 $C$ 是测地凸集，$p\in C$，$q\ne p$。$p$ 为 $q$ 在 $C$ 中的最近点，恰当对每个 $x\in C\setminus\{p\}$，从 $p$ 到 $q$ 和从 $p$ 到 $x$ 的方向夹角都至少 $\pi/2$；若这些角成立，则对该 $x$ 有 $d(q,x)^2\ge d(q,p)^2+d(p,x)^2$。

**证明。** 若 $p$ 最近，沿 $C$ 中从 $p$ 到 $x$ 的测地段前进，距离初始处的右导数非负。由（14.3），这就是夹角至少 $\pi/2$。反之，由命题 14.1，采用完整三角形 $p,q,x$ 的比较角至少为这个极限角，也至少为 $\pi/2$；比较三角形的余弦定理直接给所述平方距离界。若 $C=\{p\}$，角条件空真，结论仍成立。$\square$

角与第一变分的一般背景可对照 [Alexander、Kapovitch、Petrunin 的作者稿](https://anton-petrunin.github.io/invitation/invitation-CAT.pdf#page=17)。下一章使用同一个缩放极限，但不再只读一对方向的角，而要把它们组成完整的度量切锥。

## 习题

[查看本章题解](SOLUTIONS.md#第十四章)

<div data-mb-exercise="ch14-ex01">

**14.1** 取欧氏平面中 $p=(0,0)$、$q=(R,0)$（$R>0$），令 $\gamma(s)=(s/2,\sqrt3\,s/2)$。直接计算 (14.3) 的极限，再求 $d(\gamma(s),q)^2$ 在 $s=0$ 的右导数。

</div>

<div data-mb-exercise="ch14-ex02">

**14.2** 在三脚树的一条枝上取一点 $p$，距分叉点 $a>0$；另两条枝各取距分叉点 $b>0$ 的端点 $q_1,q_2$。求两段从 $p$ 发出的极限角及其完整比较角；如果把基点改为分叉点又会怎样？

</div>

<div data-mb-exercise="ch14-ex03">

**14.3** 令 $C=\{(u,0):u\ge0\}$，给定 $q=(a,b)$ 且 $b>0$。分别在 $a>0$、$a=0$ 与 $a<0$ 时用推论 14.4 识别最近点，并区分直角与钝角情形。

</div>

<div data-mb-exercise="ch14-ex04">

**14.4** 在命题 14.2 的欧氏图中取 $\alpha=\pi/3,\ \beta=\pi/6$，算中间交点半径 $r$ 及两端点的距离。在这个欧氏例子里角三角不等式是否取等？对应长度的三角不等式又如何？

</div>

<div data-mb-exercise="ch14-ex05">

**14.5** 对有限个点 $q_i$ 和权重 $w_i>0$，设 $E(x)=\sum_iw_i d(x,q_i)^2$。以角写出 $E$ 在 $p$ 为极小点的充要条件。用它判断三脚树的分叉点何时是 $E$ 的极小点（每枝一个 $q_i$，距分叉点 $r_i>0$）。

</div>
