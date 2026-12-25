# 第一百八十章 动态锚定惯性近端迭代的强选择与不精确图证书

上章说明，适中的惯性允许一般极大单调问题通过历史能量下降取得弱收敛。但零点有许多时，算法不必选中离指定锚点最近的零点。可以把第173章的静态 Tikhonov 正则化加入惯性预解，每一步只求一次含小强单调项的子问题，并用历史范数跟踪不断移动的静态目标。这里还要将内层求解误差转换成同一历史能量尺度，明确衰减日程为何既要趋零、又不能变得过快。

## 180.1 正则化的惯性图关系

设 $A$ 为实 Hilbert 空间 $H$ 中的极大单调关系，$Z=\operatorname{zer} A\ne\varnothing$，固定锚点 $a$。第173章给出静态路径

$$
z_\varepsilon=J_{(1/\varepsilon)A}a,\quad
0\in A z_\varepsilon+\varepsilon(z_\varepsilon-a),\qquad
z_\varepsilon\to z_*=P_Za.
$$

记 $D=\|z_*-a\|$。还可使用该章估计

$$
\|z_\varepsilon-z_\delta\|
\le D\frac{|\varepsilon-\delta|}{\max(\varepsilon,\delta)}.
$$

固定 $\tau>0,0<\alpha<1/3$，每步选 $\varepsilon_k>0$。令 $y_k=x_k+\alpha(x_k-x_{k-1})$，理想新位置为

$$
\widehat x_{k+1}
=J_{\frac{\tau}{1+\tau\varepsilon_k}A}
\left(\frac{y_k+\tau\varepsilon_k a}{1+\tau\varepsilon_k}\right).
$$

它等价于 $(y_k-\widehat x_{k+1})/\tau\in A\widehat x_{k+1}+\varepsilon_k(\widehat x_{k+1}-a)$，所以在第179章的强单调历史收缩中可取 $\mu=\varepsilon_k$。这不要求原关系自身强单调。

实际计算允许得到满足

$$
u_{k+1}\in Ax_{k+1},\qquad
r_{k+1}=u_{k+1}+\varepsilon_k(x_{k+1}-a)+(x_{k+1}-y_k)/\tau,\qquad
\|r_{k+1}\|\le\rho_k
$$

的图点，其中 $\rho_k\ge0$ 是内层容差。将此关系与准确更新的图条件相减，应用 $A+\varepsilon_k(I-a)$ 的强单调性，对 $\Delta_k=x_{k+1}-\widehat x_{k+1}$ 得

$$
\langle r_{k+1},\Delta_k\rangle
\ge(\varepsilon_k+1/\tau)\|\Delta_k\|^2.
$$

如果 $\Delta_k\ne0$，用 Cauchy–Schwarz 并除以距离；零位移情形直接成立。因此

$$
\boxed{\|\Delta_k\|\le \frac{\tau\rho_k}{1+\tau\varepsilon_k}.}
$$

这是对明确图残差的误差界，不是任意内层停止指标都能套用的结果。

## 180.2 历史距离是乘积空间中的范数

对 $(e,d)\in H\times H$ 定义

$$
\mathcal N(e,d)^2
=(1-\alpha)\|e\|^2+2\alpha\langle e,d\rangle+\alpha\|d\|^2.
$$

由上章正二次型界，这是某一等价 Hilbert 范数的平方；对应的双线性形式通过极化得到。记

$$
F_k(z)=\mathcal N(x_k-z,x_k-x_{k-1}).
$$

它正是上章 $E_k(z)$ 的平方根。固定历史，只改变目标 $z$ 到 $z'$，由范数逆三角不等式，

$$
|F_k(z)-F_k(z')|\le\mathcal N(z-z',0)
=\sqrt{1-\alpha}\|z-z'\|.
$$

固定上一位置 $x_k$，把准确新位置换成不精确点，两输入分量都增加 $\Delta_k$，所以误差对历史距离的影响不超过

$$
\mathcal N(\Delta_k,\Delta_k)=\sqrt{1+2\alpha}\|\Delta_k\|.
$$

这两个常数分别来自目标漂移和新位置误差在历史二次型中的准确系数，没有引入对未知位置大小的额外假设。

## 180.3 动态目标的跟踪递推

记 $F_k=F_k(z_{\varepsilon_k})$。用第179章正则化固定目标的一步收缩，

$$
q_k=(1+\gamma_k)^{-1/2},\qquad
\gamma_k=\min\left\{\frac{2\tau\varepsilon_k}{1+\alpha},
\frac{2(1-3\alpha)}{3\alpha}\right\}.
$$

先比较理想更新在旧目标处的历史距离，再计入实际位置误差，最后换成下一目标，得到

$$
\boxed{
F_{k+1}\le q_k F_k+
\sqrt{1+2\alpha}\frac{\tau\rho_k}{1+\tau\varepsilon_k}
+\sqrt{1-\alpha}\,D\frac{|\varepsilon_k-\varepsilon_{k+1}|}{\max(\varepsilon_k,\varepsilon_{k+1})}.
}
$$

对于 $\varepsilon_k\to0$，充分晚时 $\gamma_k=2\tau\varepsilon_k/(1+\alpha)$。由 $1-(1+\gamma)^{-1/2}=\gamma/[\sqrt{1+\gamma}(1+\sqrt{1+\gamma})]$，有 $1-q_k$ 与 $\varepsilon_k$ 同阶。尤其若 $\sum_k\varepsilon_k=\infty$，则 $\sum_k(1-q_k)=\infty$。

设递推右端的两项附加误差之和为 $b_k$，若 $b_k/(1-q_k)\to0$，则 $F_k\to0$。证明为：给定任意 $\eta>0$，充分晚时 $b_k\le(1-q_k)\eta$；于是 $(F_{k+1}-\eta)_+\le q_k(F_k-\eta)_+$，累计乘积因 $\log q_k\le-(1-q_k)$ 趋0，故 $\limsup F_k\le\eta$。让 $\eta\downarrow0$ 即得结论。

结合静态路径的强收敛和 $\|x_k-z_{\varepsilon_k}\|\le F_k/\sqrt{1-3\alpha}$，得到 $x_k\to z_*$ 强收敛。于是足够的日程条件为

$$
\varepsilon_k\to0,\quad \sum_k\varepsilon_k=\infty,\quad
\rho_k=o(\varepsilon_k),\quad
\frac{|\varepsilon_k-\varepsilon_{k+1}|}{\max(\varepsilon_k,\varepsilon_{k+1})}
=o(\varepsilon_k).
$$

它们是充分条件，并非所有能选择最近零点的日程都必须满足这些特定的比值条件。

## 180.4 幂次日程、定量跟踪与原图残差

取 $\varepsilon_k=c(k+1)^{-p}$，$c>0,0<p<1$，则相对参数变化为

$$
1-\left(1+\frac1{k+1}\right)^{-p}\le\frac{p}{k+1}.
$$

这个不等式由凸函数 $(1+s)^{-p}$ 的切线下界得到。因此相对变化为 $o(\varepsilon_k)$，而正则强度之和发散。若 $\rho_k=o(\varepsilon_k)$，上一节的充分条件成立。更精细地，若 $\rho_k=O((k+1)^{-1})$，则存在常数 $C,b>0$ 及足够晚的 $k$ 使

$$
F_{k+1}\le(1-C(k+1)^{-p})F_k+b(k+1)^{-1}.
$$

令 $s=1-p>0$，比较序列 $G_k=M(k+1)^{-s}$。由凸函数切线估计 $G_{k+1}\ge G_k-Ms(k+1)^{-s-1}$，而

$$
(1-C(k+1)^{-p})G_k+b(k+1)^{-1}
=G_k-(CM-b)(k+1)^{-1}.
$$

充分晚时 $s(k+1)^{-s}\le C/2$，取 $M\ge2b/C$ 并增大至覆盖初始比较点，则右侧不超过 $G_{k+1}$。归纳给 $F_k=O((k+1)^{-(1-p)})$。

若已知静态路径局部误差界 $\|z_\varepsilon-z_*\|=O(\varepsilon^\beta)$（$\beta>0$），则绝对位置误差为

$$
\|x_k-z_*\|
=O((k+1)^{-(1-p)}+(k+1)^{-p\beta}).
$$

两指数可在 $p=1/(1+\beta)$ 平衡，给 $O((k+1)^{-\beta/(1+\beta)})$ 的保证。第173章在原图局部误差界下所得通用静态阶 $\beta=1/2$ 对应 $p=2/3$；若独立的结构分析给 $\beta=1$，则可采用 $p=1/2$。这里平衡的是已证明的误差界，而非声称这个指数一定是算法的最优复杂度。

原图可用残差为

$$
u_{k+1}=r_{k+1}+\frac{\alpha d_k-d_{k+1}}{\tau}
-\varepsilon_k(x_{k+1}-a)\in A x_{k+1}.
$$

动态跟踪使 $x_k$ 有界，且 $d_k\to0$（由历史范数下界），所以 $u_{k+1}\to0$；在上述定量日程下，$\|u_{k+1}\|=O((k+1)^{-(1-p)}+(k+1)^{-p})$。这是原算子的图残差，不包含未知真解，只用可计算的内层图元素与位置历史。

## 180.5 退化零点集中的精确静态例

取 $H=\mathbb R^2$、$A(x_1,x_2)=(\lambda x_1,0)$，$\lambda>0$，锚点 $a=(a_1,a_2)$。零点集为 $\{0\}\times\mathbb R$，最近零点 $z_*=(0,a_2)$。静态解为

$$
z_\varepsilon=\left(\frac{\varepsilon a_1}{\lambda+\varepsilon},a_2\right),
\qquad
\|z_\varepsilon-z_*\|=\frac{\varepsilon |a_1|}{\lambda+\varepsilon}.
$$

这给 $\beta=1$，甚至在无误差界常数预设时也可直接算出。理想动态迭代的两坐标为

$$
\begin{aligned}
x_{k+1,1}&=\frac{(1+\alpha)x_{k,1}-\alpha x_{k-1,1}+\tau\varepsilon_k a_1}
{1+\tau(\lambda+\varepsilon_k)},\\
x_{k+1,2}&=\frac{(1+\alpha)x_{k,2}-\alpha x_{k-1,2}+\tau\varepsilon_k a_2}
{1+\tau\varepsilon_k}.
\end{aligned}
$$

第二坐标对应原算子完全平坦的零方向；选择到 $a_2$ 来自正则项而非原算子的强凸性。取 $p=1/2$、精确或 $\rho_k=O((k+1)^{-1})$ 的求解，上节得到任意初始历史下到 $z_*$ 的 $O((k+1)^{-1/2})$ 保证。

## 习题

<div data-mb-exercise="ch180-ex01">

从正则化预解和不精确图关系证明位置误差界 $\tau\rho_k/(1+\tau\varepsilon_k)$，明确内层残差的定义为何重要。

</div>

<div data-mb-exercise="ch180-ex02">

证明历史二次型为等价 Hilbert 范数，并推导目标改变与新点改变的两个 Lipschitz 常数。

</div>

<div data-mb-exercise="ch180-ex03">

合成动态目标跟踪递推；在所列充分日程条件下证明最近零点的强选择。

</div>

<div data-mb-exercise="ch180-ex04">

证明幂次日程与 $O(k^{-1})$ 内层误差给 $O(k^{-(1-p)})$ 跟踪率，推导静态阶平衡与原图残差率。

</div>

<div data-mb-exercise="ch180-ex05">

对第5节的秩一正半定算子求静态路径与两坐标递推。说明选择到锚点第二坐标的原因，并给出 $p=1/2$ 时绝对误差和原图残差界。

</div>

[本章习题解答](SOLUTIONS.md#第一百八十章)
