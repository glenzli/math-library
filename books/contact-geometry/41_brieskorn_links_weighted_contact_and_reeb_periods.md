# 第四十一章　Brieskorn 链的加权接触形式与 Reeb 周期

球面椭球上的 Reeb 轨道可以通过各复坐标的转速直接找出，但是一般接触流形并不如此容易计算。一个特殊而重要的族来自复超曲面在奇点附近与小球面的交，它既保留了复超曲面的几何限制，又允许定义具有统一周期结构的接触形式。本章从切空间计算出发，证明加权 Brieskorn 链是光滑接触流形，找出其精确的 Reeb 流、坐标支撑与最短周期之间的关系。最后对只有两个非零坐标的轨道细数连通分支，为下一章分析完整的周期固定集和线性返回作准备。

## 41.1 孤立奇点的 Brieskorn 链与光滑性

取 $N\ge2$、整数 $a_j\ge2$（$1\le j\le N$），在 $\mathbb C^N$ 中定义

$$
F(z)=\sum_{j=1}^N z_j^{a_j},\qquad
\rho(z)=\sum_{j=1}^N\lvert z_j\rvert^2,\qquad
\Sigma(a)=\{F(z)=0,\ \rho(z)=1\}.
\tag{41.1}
$$

$F^{-1}(0)$ 的梯度在原点之外不为零，因为只要某个 $z_j\ne0$，复偏导 $a_jz_j^{a_j-1}$ 就非零。故 $X=F^{-1}(0)\setminus\{0\}$ 是复维数 $N-1$ 的光滑复子流形。

考虑实向量场 $E=\sum_j a_j^{-1}(x_j\partial_{x_j}+y_j\partial_{y_j})$，其中 $z_j=x_j+iy_j$。它的流为 $z_j\mapsto e^{t/a_j}z_j$，并满足 $F(e^{t/a_1}z_1,\ldots,e^{t/a_N}z_N)=e^t F(z)$，故 $E$ 切于 $X$。同时

$$
d\rho(E)=2\sum_j\frac{\lvert z_j\rvert^2}{a_j}>0\qquad(z\ne0).
$$

由此可知 $\rho|_X$ 在所有正值处都是正则的，$\Sigma(a)$ 是实维数 $2N-3$ 的闭光滑流形。它非空：任选不同两坐标，使它们的 $a_j$ 次幂分别为一和负一，其余坐标为零，再沿 $E$ 流缩放直到 $\rho=1$。所需流参数存在唯一，因为非零点的 $\rho$ 从 $t\to-\infty$ 时的零单调增至 $t\to+\infty$ 时的无穷。

这种交集称为 Brieskorn 链（link）。取单位球面只是方便归一化，而任意正半径的链都能沿同一加权流建立光滑对应。下面只使用单位半径上的接触形式；对应到不同半径的形式时仍要重新检查归一化，不能由微分同胚直接断言 Reeb 时间相同。

## 41.2 由加权形式直接求 Reeb 场

在环境空间定义一形式

$$
\alpha=\frac12\sum_{j=1}^N a_j(x_j\,dy_j-y_j\,dx_j),
\qquad
\omega=d\alpha=\sum_j a_j\,dx_j\wedge dy_j
$$

并用同一符号表示它们在相关子流形上的限制。由于所有 $a_j>0$，环境的标准复结构 $J$（乘 $i$）满足 $\omega(v,Jv)=\sum_j a_j\lvert v_j\rvert^2>0$ 对 $v\ne0$ 成立。$X$ 的切空间是复子空间，因此 $\omega|_{TX}$ 非退化，即 $X$ 是辛流形。$\Sigma(a)$ 是其中的实超曲面，所以 $\omega|_{T\Sigma(a)}$ 的核恰一维：辛正交补维数为一，并由反对称性包含于该超平面。

现在直接算向量

$$
R=2JE=2\sum_j\frac1{a_j}(-y_j\partial_{x_j}+x_j\partial_{y_j}).
\tag{41.2}
$$

其流为 $\phi_t(z)_j=e^{2it/a_j}z_j$。每一项 $z_j^{a_j}$ 同乘 $e^{2it}$，故 $F=0$ 保持，且 $\rho$ 也保持。所以 $R$ 切于 $\Sigma(a)$。计算得

$$
\alpha(R)=\sum_j \lvert z_j\rvert^2=1,\qquad
\iota_R\omega=-d\rho .
\tag{41.3}
$$

第二式在 $T\Sigma(a)$ 上为零，故 $R$ 正好张成前述核。于是 $T\Sigma(a)=\mathbb RR\oplus\xi$，其中 $\xi=\ker\alpha|_{T\Sigma(a)}$。$\omega$ 在 $\xi$ 上非退化：若 $v\in\xi$ 与 $\xi$ 各向量辛配对为零，又与 $R$ 配对零，则 $v$ 属于 $\omega|_{T\Sigma(a)}$ 的核，即为 $R$ 的倍数；而 $\alpha(R)=1$ 迫使 $v=0$。所以 $\alpha\wedge(d\alpha)^{N-2}$ 非零，$\alpha$ 是接触形式。$R$ 满足定义 Reeb 场的两条方程，故

$$
\boxed{\phi_t(z)_j=e^{2it/a_j}z_j}
\tag{41.4}
$$

就是这份加权形式的精确 Reeb 流。计算关键不是环境空间无权的径向 Liouville 场必须切于复零集（它一般并不切于非同次数的零集），而是选用确实切于 $X$ 的加权向量 $E$，并配合正性不变的加权辛形式。

## 41.3 坐标支撑与最小 Reeb 周期

对 $z\in\Sigma(a)$，令 $S(z)=\{j:z_j\ne0\}$。由于 $F(z)=0$ 而 $z\ne0$，$S(z)$ 至少含两个元素。由 (41.4)，$\phi_T(z)=z$ 当且仅当对每个 $j\in S(z)$ 有 $T/(\pi a_j)\in\mathbb Z$。因此最小正周期为

$$
\boxed{T_{\min}(z)=\pi\,\operatorname{lcm}\{a_j:j\in S(z)\}.}
\tag{41.5}
$$

记所有权重的最小公倍数为 $L=\operatorname{lcm}(a_1,\ldots,a_N)$。则 $\phi_{\pi L}=\operatorname{id}$。事实上任何至少含两个指标的集合 $S$ 都可以作为某点的精确坐标支撑：取 $\lvert S\rvert$ 个等间隔单位复数 $w_j$，其总和零，将每个 $z_j$ 选作 $w_j$ 的某个 $a_j$ 次根，其余坐标零，再沿加权流 $E$ 正归一化，整个支撑不变。因此 (41.5) 中每个至少两指标的最小公倍数都会真实出现；全支撑点的正周期为 $\pi L$，从而它是整个流的最小统一正周期。允许多重覆盖时，所有正周期是这些最短周期的正整数倍。

按第二章和第三章的接触作用量约定，闭 Reeb 轨道的作用量为 $\int_\gamma\alpha$。若以 $R$ 的流时参数在 $[0,T]$ 上走完，则

$$
\mathcal A(\gamma)=\int_0^T\alpha(R)\,dt=T.
\tag{41.6}
$$

这说明改变接触形式的归一化确实改变作用量数值。若将形式整个乘以常数 $\lambda>0$，Reeb 场变为 $R/\lambda$，几何轨道不变，所有周期及作用量乘以 $\lambda$。式 (41.5) 的 $\pi$ 因子是正文选择 $\alpha$ 时确定的，不是每种写法都必须使用这一因子。

## 41.4 两坐标轨道的分支数与最大公因数

固定两个指标 $i,j$，令其他坐标为零。写 $z_i=r_i e^{i\theta_i}$、$z_j=r_j e^{i\theta_j}$。方程化为

$$
r_i^{a_i}=r_j^{a_j},\qquad r_i^2+r_j^2=1,\qquad
a_i\theta_i-a_j\theta_j=\pi\pmod{2\pi}.
\tag{41.7}
$$

前两个式子给出唯一的 $r_i,r_j>0$：令函数 $r^{a_i}-(1-r^2)^{a_j/2}$ 在 $0<r<1$ 上严格增，从负一到正一，唯一零点确定 $r_i$，再确定 $r_j$。故只剩两个角坐标的环面上的一条同余方程。

令 $d=\gcd(a_i,a_j)$，写 $a_i=dp,a_j=dq$，其中 $p,q$ 互素。整数向量 $(p,-q)$ 是本原的，可由 Bézout 恒等式补成一个行列式 $\pm1$ 的整数矩阵。因此在环面某个整数可逆坐标变换中，第一角坐标正是 $\psi=p\theta_i-q\theta_j$，约束变为 $d\psi=\pi\bmod2\pi$。它有 $d$ 个不同解，每个解固定第一坐标、第二坐标自由。所以这一两坐标链恰为 $d$ 个圆的互不相交并。

Reeb 场在每个圆上处处非零，且沿角度的速率为 $(2/a_i,2/a_j)$，与 $p\theta_i-q\theta_j$ 不变相容。每个圆就是一条简单闭 Reeb 轨道，周期为 $\pi\operatorname{lcm}(a_i,a_j)$。固定某一圆，在一个最短周期内两角坐标的绕数分别为

$$
\frac{\operatorname{lcm}(a_i,a_j)}{a_i}=q,\qquad
\frac{\operatorname{lcm}(a_i,a_j)}{a_j}=p.
\tag{41.8}
$$

它们互素，因此走一圈时不会重复走同一几何圆多次。不同两指标所对应的链在整个 $\Sigma(a)$ 中互不相交，因为两份非空精确支撑不同。例如 $a=(2,4,5)$：支撑 $\{1,2\}$ 有两条简单轨道，周期 $4\pi$；支撑 $\{1,3\}$ 有一条，周期 $10\pi$；支撑 $\{2,3\}$ 有一条，周期 $20\pi$。全支撑点也有周期 $20\pi$。注意此时某个两坐标圆的最短周期恰与整个流的统一周期相等，这会影响下一章的线性退化判据。

## 习题

<div data-mb-exercise="ch41-ex01">

**练习 41.1。** 对 $a=(2,3,7)$，验证 $F$ 在 $(1,e^{i\pi/3},0)$ 为零，解释为什么沿加权流缩到单位球面时不改变非零坐标集合；计算所得点的最短 Reeb 周期。

</div>

<div data-mb-exercise="ch41-ex02">

**练习 41.2。** 展开坐标计算加权一形式的 $d\alpha$、$\alpha(R)$ 和 $\iota_Rd\alpha$。若漏掉一形式中的 $1/2$ 因子而其他参数不变，原来的 $R$ 是否仍是 Reeb 场？怎样修改？

</div>

<div data-mb-exercise="ch41-ex03">

**练习 41.3。** 对两权重 $a_1=6,a_2=10$，计算两坐标链的圆分支数、简单轨道周期以及绕两个角坐标的绕数。若另加一个权重 $15$，全支撑点的最短周期怎样改变？

</div>

<div data-mb-exercise="ch41-ex04">

**练习 41.4。** 对 $a=(3,3,3,3)$，给出链的实维数和每个点的最短周期，并证明尽管支撑可不同，这里没有更加短的特殊闭 Reeb 轨道。

</div>

<div data-mb-exercise="ch41-ex05">

**练习 41.5。** 在 $a=(2,2,\ldots,2)$、共 $N$ 个权重的情况下，写 $z=x+iy$（$x,y\in\mathbb R^N$），证明该链可与 $\mathbb R^N$ 中的有序正交单位二标架空间互相显式变换，并写出 Reeb 流对二标架的旋转作用。

</div>
