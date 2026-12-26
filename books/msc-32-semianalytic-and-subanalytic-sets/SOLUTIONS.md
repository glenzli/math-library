# 习题解答

## 第一章　有限个解析符号能描述哪些集合

<div data-mb-solution="subanalytic-01-sign-cells-answer" data-mb-for="subanalytic-01-sign-cells">

**1.1　切去圆盘的一块。** 在 $A$ 的条件上添加 $y>x$，其中 $x\ge0$ 已经推出 $y>0$，可以省去原先的 $y\ge0$。得到三个符号条件

$$
x\ge0,\qquad y-x>0,\qquad 1-x^2-y^2>0.
$$

原点及直线 $y=x$ 上的点都不满足第二式。圆周 $x^2+y^2=1$ 上的点都不满足第三式。正 $y$ 轴在圆盘内部的部分仍满足全部条件。

</div>

<div data-mb-solution="subanalytic-01-analytic-pullback-answer" data-mb-for="subanalytic-01-analytic-pullback">

**1.2　解析拉回后仍看得见参数。** 把 $x=s$、$y=t^2-s$ 代入，得到 $s\ge0$ 与 $0<t^2-s<s$。双重不等式等价于 $t^2/2<s<t^2$，下界已蕴含 $s\ge0$。固定 $t\ne0$，容许区间为 $(t^2/2,t^2)$。当 $t=0$ 时两端相等，没有容许的 $s$。因此这个拉回甚至可由多项式符号描述。

</div>

<div data-mb-solution="subanalytic-01-one-dimensional-signs-answer" data-mb-for="subanalytic-01-one-dimensional-signs">

**1.3　零点两侧的判断。** 指数函数严格递增，故 $e^t-1$ 在 $t<0$ 为负、$t>0$ 为正，并在 $0$ 为零。$t-1$ 在 $t<1$ 为负、$t>1$ 为正。乘积在 $(-\infty,0)$ 为正，在 $(0,1)$ 为负，在 $(1,\infty)$ 为正，并在两个端点为零。因此

$$
E=(-\infty,0]\cup[1,\infty).
$$

对 $p=0$ 取 $0<\varepsilon<1$，选取左分片和基点。对 $p=1$ 用同样范围的 $\varepsilon$，选取基点和右分片。

</div>

<div data-mb-solution="subanalytic-01-vanishing-germ-answer" data-mb-for="subanalytic-01-vanishing-germ">

**1.4　折线的消失芽。** 条件 $1-x^2>0$ 与下列两组条件的并一起描述所给集合

$$
(x\ge0\ \text{且}\ y-x=0)\quad\text{或}\quad(x\le0\ \text{且}\ y+x=0).
$$

对每个固定 $x$ 至多有一个 $y$，所以任意开球都不能含于 $A$。函数 $g(x,y)=y^2-x^2$ 给出所需的非零消失芽。若一次齐次式 $a x+b y$ 在两支附近消失，则对小正数 $x$ 代入 $y=x$ 得 $a+b=0$，对小负数 $x$ 代入 $y=-x$ 得 $a-b=0$，因此 $a=b=0$。

</div>

<div data-mb-solution="subanalytic-01-accumulating-points-answer" data-mb-for="subanalytic-01-accumulating-points">

**1.5　孤立点可以在哪里聚集。** 对任意非零环境点 $p$，取一个闭包避开零的有界开邻域。在其中至多出现有限个 $1/k$，因为在该邻域内 $|t|$ 有正下界。若这些点为 $a_1,\dots,a_m$，取 $\prod_i(t-a_i)=0$ 描述该交集，空时可用 $1=0$。但在原点的任意右邻域内同时含有足够小的 $1/k$ 与相邻两个这类点之间的中点，后者不属于 $E$。因此不能选择一整个右分片，也不能省去它，违反一维半解析的局部形状。

</div>

## 第二章　消去一个参数以后还剩下什么

<div data-mb-solution="subanalytic-02-compact-projection-answer" data-mb-for="subanalytic-02-compact-projection">

**2.1　紧见证与遗漏的端点。** 对 $t\in[-2,1]$，$t^2$ 位于 $[0,4]$。每个 $x\in[0,4]$ 都可以取 $t=-\sqrt x$，故投影恰为 $[0,4]$。见证是闭区间的连续图像，因此紧，其投影也是闭集。去掉 $t=-2$ 后，$x=4$ 已无合法平方根，因为 $t=2$ 也超出参数域。每个 $x\in[0,4)$ 仍由 $-\sqrt x$ 给出，所以新的投影恰为 $[0,4)$。新的见证有界且半解析，但因遗漏极限 $(4,-2)$ 而不紧，投影也遗漏了它的端点 $4$。

</div>

<div data-mb-solution="subanalytic-02-fiber-intersection-answer" data-mb-for="subanalytic-02-fiber-intersection">

**2.2　两个参数同时存在。** 共同见证是

$$
\{(x,t,s):x=t^2=3-s^2,\ 0\le t\le2,\ s^2\le2\}.
$$

$B_1$ 的投影是 $[0,4]$，因为可取 $t=\sqrt x$。$B_2$ 的投影是 $[1,3]$，因为可取 $s=\sqrt{3-x}$。因此任何共同见证的投影都在 $[1,3]$。反过来若 $1\le x\le3$，这两个根可以同时选取，符合全部条件，故共同见证的投影就是 $[1,3]$，也就是原投影之交。共同见证由闭多项式条件给出且有界，因此紧。

</div>

<div data-mb-solution="subanalytic-02-polynomial-model-answer" data-mb-for="subanalytic-02-polynomial-model">

**2.3　用多项式代替指数。** 一组等价条件为

$$
X^2\le1,\qquad Y^2\le X^2,\qquad Z^2\le X^2,\qquad XZ=Y^2.
$$

代入 $(X,Y,Z)=(s,st,st^2)$，每个条件都因 $|s|,|t|\le1$ 成立。反过来若 $X\ne0$，取 $s=X$、$t=Y/X$，由前两个不等式可知参数在所需区间内，且 $st^2=Y^2/X=Z$。若 $X=0$，第二、三个不等式给出 $Y=Z=0$，该点由 $s=0$ 表示。于是这组多项式条件恰好描述给定的像。

</div>

<div data-mb-solution="subanalytic-02-away-from-origin-answer" data-mb-for="subanalytic-02-away-from-origin">

**2.4　像中的问题集中在哪里。** 在开集 $X\ne0$ 上，原像参数必须是 $s=X$、$t=Y/X$。故等价条件为

$$
X^2\le1,\qquad Y^2\le X^2,
\qquad Z-X\exp(Y/X)=0.
$$

左边的函数在所给开集内都实解析，反过来这些条件也保证恢复的参数属于 $[-1,1]^2$。$X=0$ 的点若不等于原点，则不在 $E$ 内。因为 $E$ 是紧集，这样的点有一个与 $E$ 不相交的开邻域，在该邻域中用恒假条件即可描述。所以原点是 $E$ 唯一没有半解析描述的点。

</div>

<div data-mb-solution="subanalytic-02-one-sided-box-answer" data-mb-for="subanalytic-02-one-sided-box">

**2.5　把参数限制在第一象限。** 映射 $(s,t)\mapsto(s,st,se^{2t})$ 在整个实平面上实解析，参数盒 $[0,1]^2$ 紧且半解析，故命题 2.2 给出紧次解析性。对固定的 $X\ne0,Y$，像中至多有一个 $Z=Xe^{2Y/X}$，所以内部为空。

设 $F$ 为在原点附近沿 $E_+$ 消失的实解析函数，$F_n$ 为其齐次项。固定 $0<t<1$ 后，在充分小的 $s$ 上有收敛展开

$$
F(s,st,se^{2t})=\sum_{n\ge0}s^n F_n(1,t,e^{2t}).
$$

若某个系数非零，取最小的这类 $n$。用 $s^n$ 除级数并令 $s\downarrow0$，极限是该非零系数。但左边在充分小的正 $s$ 上一直为零，矛盾。因此对每个 $0<t<1$，所有系数为零。每个系数又是 $\sum_k P_k(t)e^{2kt}$ 这种解析函数，依定理 2.3 证明中的解析恒等论证，它在实线上恒为零。取最大的非零 $P_k$ 并除以对应指数，令 $t\to+\infty$ 得 $P_k(t)\to0$，矛盾。故所有 $P_k$ 为零，且每个 $F_n$ 的全部系数随之为零。原点不存在沿 $E_+$ 消失的非零解析芽。结合空内部与引理 1.4，即知它在原点不半解析。

</div>
