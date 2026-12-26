# 习题解答

## 第一章　同一个方格的两条对角线怎样共享差商

<div data-mb-solution="discrete-ca-01-conjugation-fails-answer" data-mb-for="discrete-ca-01-conjugation-fails">

**1.1** 在该格面上的对角位移是 $C-A=h(1+i)$ 和 $D-B=h(-1+i)$。对 $F(z)=\overline z$，相应差商为

$$
\frac{1-i}{1+i}=-i,\qquad \frac{-1-i}{-1+i}=i.
$$

二者不同，故复共轭不满足这张面的对角方程。对于 $F(z)=z$，两条对角线的函数增量都等于各自的位移，所以差商都为一。

</div>

<div data-mb-solution="discrete-ca-01-cubic-circulation-answer" data-mb-for="discrete-ca-01-cubic-circulation">

**1.2** 令 $a,b,c,d$ 为按逆时针排列四个角上的函数值。对 $F(z)=z^3$，有 $a=0$、$b=h^3$、$c=(-2+2i)h^3$、$d=-ih^3$。因此 $i(b-d)=(-1+i)h^3$，由命题 1.1 的边和公式，积分为

$$
\tfrac h2(1-i)\bigl(a-c+i(b-d)\bigr)
=\tfrac{h^4}2(1-i)^2=-ih^4.
$$

因为 $h>0$，这是非零复数，故该格面上的对角方程失败。

</div>

<div data-mb-solution="discrete-ca-01-grid-product-potential-answer" data-mb-for="discrete-ca-01-grid-product-potential">

**1.3** 以 $(m,n)$ 为左下角的格面，其逆时针边权依次为 $n$、$m+1$、$-(n+1)$ 和 $-m$，和为零，所以格面闭。函数 $P(m,n)=mn$ 在右向边上的差为 $(m+1)n-mn=n$，在上向边上的差为 $m(n+1)-mn=m$，对反向边则自动取反。它在原点取零，故由整格原函数唯一性，它就是所求的归一化原函数。计算适用于任意整数 $m,n$，包括负坐标。

</div>

<div data-mb-solution="discrete-ca-01-quadratic-primitive-answer" data-mb-for="discrete-ca-01-quadratic-primitive">

**1.4** 写边为 $z\to z+d$，其中 $d\in\{\pm h,\pm ih\}$，因此 $d^3=h^2\overline d$。代入给定 $P$ 得

$$
P(z+d)-P(z)=z^2d+zd^2+\tfrac13d^3+\tfrac16h^2\overline d
=z^2d+zd^2+\tfrac12d^3.
$$

最后一式正等于 $\frac12(z^2+(z+d)^2)d=\omega_F(z,z+d)$。又 $P(0)=0$，所以它是归一化离散原函数。已知 $z^2$ 离散解析，由定理 1.3，从它的梯形边赋值求得的原函数也离散解析。

</div>

<div data-mb-solution="discrete-ca-01-missing-square-cycle-answer" data-mb-for="discrete-ca-01-missing-square-cycle">

**1.5** 把八个格面都按逆时针方向求边和。两格面共享的边方向相反，故抵消，剩下外边界逆时针和内边界顺时针。由于各格面和为零，外边界的逆时针周期等于内边界的逆时针周期。对正文的 $\omega(u,v)=\int_{[u,v]}(\zeta-c)^{-1}\,d\zeta$，内外两条逆时针闭路都围住 $c$，Cauchy 积分公式给出两个周期均为 $2\pi i$。若原函数存在，任何闭路的边差都将望远镜相消为零，故这个非零周期排除了原函数。

</div>

## 第二章　黑格上的调和数据怎样在白格上找到共轭

<div data-mb-solution="discrete-ca-02-checkerboard-stencil-answer" data-mb-for="discrete-ca-02-checkerboard-stencil">

**2.1** 任意格面的两个黑角同取零，两个白角同取一，因此两条对角线的函数差都是零，满足对角方程。在黑点处，四个轴向邻点为白色，其平均为一。四个对角邻点为黑色，其平均为零，恰等于中心值。故对角平均公式成立，轴向平均公式在黑点失效。

</div>

<div data-mb-solution="discrete-ca-02-square-conjugate-answer" data-mb-for="discrete-ca-02-square-conjugate">

**2.2** 令 $p=x+iy$ 为黑点。对角邻点 $q=p+h(\epsilon+i\delta)$，其中 $\epsilon,\delta\in\{-1,1\}$。其读数差为

$$
u(q)-u(p)=2h(\epsilon x-\delta y)+h^2(\epsilon^2-\delta^2)=2h(\epsilon x-\delta y).
$$

对四种符号求和为零，故 $u$ 调和。若 $w_-\to w_+$ 为相交的白边，则 $w_+-w_-=i(q-p)$，并且 $w_++w_-=p+q$。由平方差公式，$w_+^2-w_-^2=i(q^2-p^2)$。取虚部得 $v(w_+)-v(w_-)=\operatorname{Re}(q^2-p^2)=u(q)-u(p)$。这正是定理 2.3 中的边差关系，故 $v(x+iy)=2xy$ 是一个共轭。

</div>

<div data-mb-solution="discrete-ca-02-real-analytic-values-answer" data-mb-for="discrete-ca-02-real-analytic-values">

**2.3** 若四个格角的值都为实数，对角方程左边是实数，右边是实数乘 $i$，故两边都为零。于是每对对角邻点的值相等。黑格的对角图连通，因为每个黑点都可写成 $m h(1+i)+n h(-1+i)$，其中 $m,n$ 为整数。白格是它的平移，亦连通。因此 $F$ 在黑格为一个实常数，在白格为另一个实常数。反过来，两种颜色各赋任意实常数都会使每条对角差为零。两份常数可以不同。

</div>

<div data-mb-solution="discrete-ca-02-nonharmonic-circulation-answer" data-mb-for="discrete-ca-02-nonharmonic-circulation">

**2.4** 对黑点 $p=x+iy$，四个对角邻点中有两个的横坐标为 $x+h$，另两个为 $x-h$，故

$$
\sum_{q\text{ 为 }p\text{ 的对角邻点}}(u(q)-u(p))
=2(x+h)^2+2(x-h)^2-4x^2=4h^2.
$$

除以 $2h^2$ 得 $\Delta_\diamond u(p)=2$。由中心为 $p$ 的白方格的有向边和公式，逆时针 $\eta$ 积分为 $4h^2$，不为零。若全白格上有 $v$ 使边赋值等于其边差，这个闭路积分必须为零，故这样的 $v$ 不存在。

</div>

<div data-mb-solution="discrete-ca-02-diagonal-dirichlet-answer" data-mb-for="discrete-ca-02-diagonal-dirichlet">

**2.5** 黑格的对角邻点在给定坐标中就是 $(m\pm1,n)$ 与 $(m,n\pm1)$。在 $K$ 的所有点令 $u(m,n)=m+2n$。在内部点，四个邻点值分别是 $u+1,u-1,u+2,u-2$，平均恰为 $u$。故这是所需延拓。若另有一个延拓，则其差在 $K^\circ$ 上对角调和，并在 $\partial_\diamond K$ 上为零。$K$ 在对角图中连通，由推论 2.2 知差在全 $K$ 上恒零，所得延拓唯一。

</div>
