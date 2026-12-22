# 第十一章　给凸体包一层，如何从体积读出表面积

给一个长方形向外包一层厚度为 $r$ 的材料，四条边旁边长出四个薄长方形，四个角旁边长出四片扇形。如果能把这些新增部分逐块认清，就知道哪些体积增长与 $r$ 成正比，哪些必须等到 $r^2$ 才出现。真正决定每块材料归属的，是它离原图形的哪一点最近。用这条规则可以在任意维数数出凸多面体的外层，再用逼近让结论适用于一般凸体。

## 11.1 最近点把外层按面分块

沿用第二章的欧氏投影 $P_K$。设 $P\subset\mathbb R^d$ 为有非空内部的紧凸多面体，$d\ge2$。对非空面 $F$（包括整个 $P$），记 $k=\dim F$，$L_F=\operatorname{span}(F-F)$；在 $x\in\operatorname{relint}F$ 定义
$$
N_F=\{u\in\mathbb R^d:\langle u,y-x\rangle\le0\ \text{对所有 }y\in P\}.
\tag{11.1}
$$
这里 $\operatorname{relint}$ 是相对于仿射包的内部。若 $w\in L_F$，$x$ 沿 $\pm w$ 小走一段仍在 $F$ 中，故式 (11.1) 要求 $\langle u,w\rangle=0$。因此 $N_F\subset L_F^\perp$，而 $x$ 在 $\operatorname{relint}F$ 内改变只会移动一个 $L_F$ 中的向量，不影响式 (11.1)。称 $N_F$ 为该面的**外法锥**，它由能把该面顶在最外侧的方向组成。

**引理 11.1（平行体的面分解）。** 对任意 $r>0$，$P+rB_d$ 是以下两两不交的集合的并，索引遍历 $P$ 的非空面：
$$
\{x+u:\ x\in\operatorname{relint}F,\ u\in N_F,\ |u|\le r\}.
\tag{11.2}
$$
这块的 $d$ 维体积为
$$
\operatorname{vol}_k(F)\,r^{d-k}
 \operatorname{vol}_{d-k}(N_F\cap B_d),
\tag{11.3}
$$
其中两个低维体积分别在 $\operatorname{aff}F$ 与 $L_F^\perp$ 中测量。零维单点的零维体积约定为 $1$。

**证明。** 对任意 $z\in P+rB_d$，有 $d(z,P)\le r$；反过来若距离至多为 $r$，取最近点即可写出 Minkowski 和的表示。由命题 2.4，$x=P_P(z)$ 当且仅当 $u=z-x$ 满足式 (11.1) 的不等式。每个 $x\in P$ 在唯一一个面的相对内部：在有限半空间表示中，把在 $x$ 取等号的所有约束固定成等式，所得面包含 $x$，而其余不等式在 $x$ 处严格，故 $x$ 处在该面的相对内部。若另一面也以 $x$ 为相对内点，这些活跃约束在它上面恒取等号，故它包含于前一面；反过来，另一面的支撑线性函数在前一面的相对内点 $x$ 取极值，只能在前一面的仿射包上恒定，故前一面也包含于它。对整个 $P$ 的情形可取常值支撑函数。现在 $z$ 的归属就是 $x$ 所在面的归属，单值投影保证各块不交。

再在 $\operatorname{aff}F$ 中取一个原点，按 $L_F\oplus L_F^\perp$ 作正交坐标分解。式 (11.2) 是 $\operatorname{relint}F$ 与 $N_F\cap rB_d$ 的直积之平移，体积等于两者相应维数的体积之积。面的相对边界是有限个低维面的并，体积为零，所以可用 $F$ 的体积代替其相对内部的体积。最后 $N_F$ 是锥，缩放使第二个体积乘 $r^{d-k}$。这说明式 (11.3)。

## 11.2 从多面体的系数到所有凸集

**定理 11.2（Steiner 平行体积公式）。** 对任意非空紧凸集 $K\subset\mathbb R^d$，存在非负实数 $c_0(K),\ldots,c_d(K)$，使
$$
\operatorname{vol}_d(K+rB_d)=\sum_{j=0}^d c_j(K)r^j,\qquad r\ge0.
\tag{11.4}
$$
其中 $c_0(K)=\operatorname{vol}_d(K)$、$c_d(K)=\kappa_d$。若 $P$ 是满维紧凸多面体，则
$$
c_j(P)=\sum_{\dim F=d-j}
 \operatorname{vol}_{d-j}(F)\operatorname{vol}_{j}(N_F\cap B_d).
\tag{11.5}
$$

**证明。** 对满维多面体，式 (11.5) 是按维数合并式 (11.3) 的结果。常数项是 $F=P$ 给出的体积，因为其法空间是零维，故式 (11.4) 在 $r=0$ 也成立。

先推广到有非空内部的 $K$。用 $K$ 中的有限 $\varepsilon_\ell$ 网取凸包，$\varepsilon_\ell\downarrow0$，并在每个点表中加入事先固定的 $d+1$ 个仿射无关内点。记所得多面体为 $P_\ell$。它们都在 $K$ 内，都包含同一个闭球 $b+\delta B_d$（例如取包含在固定单纯形内部的小球），并有 $K\subset P_\ell+\varepsilon_\ell B_d$。因此对任意 $r\ge0$，令 $A=P_\ell+rB_d$，便有
$$
A\subset K+rB_d\subset A+\varepsilon_\ell B_d
 \subset b+(1+\varepsilon_\ell/\delta)(A-b).
\tag{11.6}
$$
最后一个包含利用 $\delta B_d\subset A-b$ 与凸性。比较体积后，由缩放因子趋于 $1$，得到各固定 $r$ 的体积收敛。取 $d+1$ 个不同的非负半径，对次数最多 $d$ 的多项式而言，这些取值通过可逆的 Vandermonde 矩阵唯一决定全部系数；故 $c_j(P_\ell)$ 逐项收敛，极限仍非负。此后任意固定 $r$ 的多项式值也逐项收敛，得到式 (11.4)。

若 $K$ 没有内部，取凸体 $K+\varepsilon B_d$。对每个 $r\ge0$，$(K+\varepsilon B_d)+rB_d$ 在 $\varepsilon$ 沿递减序列趋于零时下降到 $K+rB_d$，体积从上连续。再用同一个有限取值决定系数的论证即可。常数项由 $r=0$ 读出。为确知最高项，取 $b\in K$ 与 $R>0$ 使 $K\subset b+RB_d$。则
$$
b+rB_d\subset K+rB_d\subset b+(r+R)B_d.
$$
除体积以 $r^d$ 再令 $r\to\infty$，两侧均趋于 $\kappa_d$，即 $c_d(K)=\kappa_d$。

Vandermonde 这一步很有用：虽然逼近时凸集上的面数和法锥可能不断变化，要追踪全部系数却只需追踪固定的 $d+1$ 个外层体积。

**例题 11.3（多边形的系数）。** 求一个凸多边形的平行集面积多项式。

**解。** 在平面内，一个凸多边形的每条边有一条外法射线，其单位厚度的法区间长度为 $1$。所以按式 (11.5)，
$$
\operatorname{area}(P+rB_2)=\operatorname{area}(P)+{\rm perimeter}(P)\,r+\pi r^2.
$$
每个顶点给一个外扇形；其圆心角为该顶点的外角。所有扇形的角度之和为 $2\pi$，这也可由最高项为 $\kappa_2=\pi$ 反推核对。

## 11.3 用一阶系数得到等周下界

对有非空内部的紧凸集定义其**外平行面积**
$$
S_\parallel(K)=\left.\frac{d}{dr^+}\operatorname{vol}_d(K+rB_d)\right|_{r=0}
=c_1(K).
$$
若 $K$ 是满维多面体，式 (11.5) 中每个 $d-1$ 维面的外法锥是一条射线：它包含外法向、只能沿法线取向，并因体内点严格在面的内侧而不含反向。故 $S_\parallel(P)$ 正是所有面片的 $(d-1)$ 维体积之和。球 $RB_d$ 的 $S_\parallel$ 则由 $\kappa_d(R+r)^d$ 的导数直接读出。这里从外层体积定义面积，不预设一般边界的面积公式。

**推论 11.4（凸体的外平行等周不等式）。** 对有非空内部的紧凸集 $K\subset\mathbb R^d$，
$$
S_\parallel(K)\ \ge\
 d\,\kappa_d^{1/d}\operatorname{vol}_d(K)^{(d-1)/d}.
\tag{11.7}
$$
系数最佳，且球取等号。

**证明。** 设 $V=\operatorname{vol}_d(K)>0$。式 (10.5) 给出
$$
\frac{\operatorname{vol}_d(K+rB_d)^{1/d}-V^{1/d}}{r}
 \ge \kappa_d^{1/d}\quad(r>0).
$$
由式 (11.4)，左边在 $r\downarrow0$ 时趋于 $S_\parallel(K)/(d V^{(d-1)/d})$，整理即得。对球，其体积根恰为 $\kappa_d^{1/d}(R+r)$，所以取等号且系数不能增大。本证明不分类其余可能的等号情形。

对于多边形，式 (11.7) 就是周长平方至少为 $4\pi$ 倍面积；对于一般的凸多面体，它约束棱角不同的形状却只使用总体积。关于平行体积系数与更一般的混合体积，可对照 Rolf Schneider 的 [Convex Bodies: The Brunn–Minkowski Theory](https://doi.org/10.1017/CBO9781139003858)。

## 习题

[查看本章题解](SOLUTIONS.md#第十一章)

<div data-mb-exercise="ch11-ex01">

**练习 11.1。** 用最近点的分块算出边长 $a,b>0$ 的长方形的外平行面积多项式。让 $b\downarrow0$，求长为 $a$ 的线段外平行集的面积并检验线段极限。

</div>

<div data-mb-exercise="ch11-ex02">

**练习 11.2。** 求三维长方体边长为 $a,b,c>0$ 时 $\operatorname{vol}_3(P+rB_3)$ 的全部系数。标明面、棱、点各自对应的法区及贡献。

</div>

<div data-mb-exercise="ch11-ex03">

**练习 11.3。** 凸多边形删去共线冗余顶点以后，顶点内角记为 $\alpha_v$。证明顶点法锥的角度是 $\pi-\alpha_v$；用法锥算出 $r^2$ 的系数，并利用定理 11.2 反求所有这些角度之和。

</div>

<div data-mb-exercise="ch11-ex04">

**练习 11.4。** 设非空紧凸集 $K_\ell$ 在 Hausdorff 距离下收敛到 $K$，都允许没有内部。证明每个平行体积系数 $c_j(K_\ell)$ 收敛到 $c_j(K)$。提示：先比较一个固定正半径 $r$ 的外平行集，不必先比较 $r=0$。

</div>

<div data-mb-exercise="ch11-ex05">

**练习 11.5。** 对面积为 $A>0$ 的凸多边形和周长 $P_0$，直接计算 $\sqrt{A+P_0r+\pi r^2}$ 的二阶导数，并说明其凹性与平面等周不等式如何等价。非退化长方形是否可能取等号？

</div>
