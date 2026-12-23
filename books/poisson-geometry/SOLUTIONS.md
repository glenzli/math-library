# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 由命题 1.2 的 Leibniz 法则及式 $(1.2)$，
$$
\{x_1x_2,x_3\}
=x_2\{x_1,x_3\}+x_1\{x_2,x_3\}
=-x_2^2+x_1^2 .
$$
同样，
$$
\{F,x_3\}
=2x_1\{x_1,x_3\}+2x_2\{x_2,x_3\}
=-2x_1x_2+2x_2x_1=0 .
$$
不过，
$$
\{F,x_1\}=2x_2\{x_2,x_1\}=-2x_2x_3,
$$
例如在 $(0,1,1)$ 取值 $-2$。因此 $F$ 不满足定义 1.8 中对所有 $g$ 的要求，不是 Casimir。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 因为 $\nabla f_u=u$，定义 1.11 将问题化为 $p\times u=v$。若 $p=0$，则 $v=0$ 时所有 $u$ 都是解，$v\ne0$ 时无解。

若 $p\ne0$，命题 1.12 给出 $\operatorname{im}P_p=p^\perp$，所以当且仅当 $p\cdot v=0$ 时有解。在这个条件下，一个特解是
$$
u_0=\frac{v\times p}{|p|^2}.
$$
确实，由向量三重积公式 $p\times(v\times p)=|p|^2v-(p\cdot v)p$，有 $p\times u_0=v$。两个解之差属于 $\ker P_p=\mathbb R p$；反过来，加上任意核里的向量都不会改变 $p\times u$。故全部解为 $u=u_0+\lambda p$，其中 $\lambda\in\mathbb R$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 若 $F$ 是 Casimir，取 $g=x_i$。由式 $(1.3)$，$\{F,x_i\}(p)=X_F(p)\cdot e_i=0$，所以 $X_F(p)=0$。对 $p\ne0$，命题 1.12 说明 $\nabla F(p)\in\mathbb R p$。因此沿 $S_r$ 中的任一光滑曲线，曲线速度与位置向量垂直，$F$ 沿曲线的导数为零。

为说明这推出整张球面上的常值，取 $p,q\in S_r$。若 $q\ne-p$，则 $(1-t)p+tq$ 在 $0\le t\le1$ 上从不为零：内点处若为零，等长条件将迫使 $q=-p$。所以
$$
\gamma(t)=r\,\frac{(1-t)p+tq}{|(1-t)p+tq|}
$$
是连接 $p,q$ 的球面曲线，$F\circ\gamma$ 的导数为零，故 $F(p)=F(q)$。若 $q=-p$，取一个与 $p$ 垂直、长度为 $r$ 的中间点，分两段使用同一论证。

反过来，若 $F$ 在每张 $S_r$ 上为常数，则对 $p\ne0$，沿球面内任意曲线求导，得到 $\nabla F(p)\cdot v=0$ 对所有 $v\in T_pS_{|p|}$ 成立。由命题 1.12，$\nabla F(p)$ 因而平行于 $p$，所以 $X_F(p)=0$。而在原点 $P_0=0$，同样有 $X_F(0)=0$。由式 $(1.3)$，这说明 $F$ 是 Casimir。

最后，对每个 $i$，函数 $t\mapsto F(te_i)$ 是可微偶函数，因为 $te_i$ 与 $-te_i$ 在同一张球面上。它在零处的导数等于自己的负值，故 $\partial_iF(0)=0$，从而 $\nabla F(0)=0$。这个限制来自附近球面上的常值条件和 $F$ 的全空间光滑性，不是来自原点处的括号；原点处的括号本身不检验任何梯度。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 乘以固定的光滑函数 $a$ 保持取值的光滑性、实双线性和反对称性。把原括号的 Leibniz 法则两边乘以 $a$，就得到新括号的 Leibniz 法则。因此可以应用命题 1.5。

由式 $(1.2)$，三个循环坐标括号依次为 $a x_3,a x_1,a x_2$。新括号的坐标 Jacobiator 为
$$
\begin{aligned}
J_a(x_1,x_2,x_3)
&=\sum_{i=1}^3\{x_i,a x_i\}_a\\
&=a\sum_{i=1}^3x_i\{x_i,a\}
=\frac a2\{|x|^2,a\}=0 .
\end{aligned}
$$
第二个等号用到 $\{x_i,x_i\}=0$；最后一个等号用到命题 1.9。由坐标判据，新括号是 Poisson 括号。

按定义 1.11 的方式读取梯度，新的线性映射为 $u\mapsto a(p)P_p(u)$。若 $a(p)=0$，它是零映射；若 $a(p)\ne0$，它与 $P_p$ 有相同的像。由命题 1.12，新括号在 $p\ne0$ 且 $a(p)\ne0$ 时秩为二，其余情形秩为零。当 $a=x_3$ 时，秩为零的点集恰是平面 $p_3=0$，其中包括原点。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 先设 $r>0$。若 $k\in\mathcal A$ 在 $S_r$ 上为零，则沿球面曲线求导表明，对每个 $p\in S_r$，$dk_p$ 在 $T_pS_r$ 上为零。对任意 $h\in\mathcal A$，命题 1.12 给出 $X_h(p)\in T_pS_r$，因此由式 $(1.3)$，
$$
\{h,k\}(p)=dk_p(X_h(p))=0 .
$$
由反对称性，$\{k,h\}$ 限制到 $S_r$ 也为零。同一个球面函数的两个延拓之差正是这样的 $k$。逐个替换两个延拓，所得括号的限制都不变，故定义与选择无关。

限制保留实线性组合和逐点乘积，所以 $\mathcal A_r$ 是实函数代数。由命题 1.2，$\{f,g\}$ 光滑，其限制确实属于 $\mathcal A_r$；实双线性与反对称性也从原括号继承。若 $u,v,w$ 分别是 $f,g,h$ 的限制，可以用 $gh$ 延拓 $vw$，从而
$$
\{u,vw\}_{S_r}
=\{f,gh\}|_{S_r}
=\{u,v\}_{S_r}w+v\{u,w\}_{S_r}.
$$
计算 Jacobiator 时，可以用 $\{g,h\}$ 延拓内层括号 $\{v,w\}_{S_r}$，另外两项也作相应的循环选择。所以球面括号的 Jacobiator 等于 $J(f,g,h)|_{S_r}$，由命题 1.6 它为零。这验证了定义 1.1 的全部条件。

若 $S_0=\{0\}$，任意两个延拓的括号在原点都取值零，因为式 $(1.1)$ 在那里与零向量做点积。因此构造与延拓选择无关，并给出单点函数代数上的零括号。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。** 只需检验坐标三元组的 Jacobiator。前两项的内层括号为零，第三项为 $\{z,1+x^2\}=0$，因而由引理 1.3、1.4 的坐标检验，确是 Poisson 括号。令 $a=1+x^2$。$X_x=a\,\partial_y$、$X_y=-a\,\partial_x$，两者处处独立且都切于 $z$ 固定的平面，所以这些平面就是叶。由 (2.3) 得 $\omega_L=a^{-1}\,dx\wedge dy$。取
$$
q=x,\qquad p=\frac{y}{1+x^2},\qquad z=z .
$$
沿叶有 $dq\wedge dp=(1+x^2)^{-1} dx\wedge dy$，因为 $dp$ 中与 $dx$ 平行的项在楔积中消失。直接计算也是 $\{q,p\}=1$。逆映射是 $x=q,\ y=(1+q^2)p,\ z=z$，故这组坐标实际上在整个 $\mathbb R^3$ 上有效，坐标像为 $\mathbb R^3$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。** 在小开集把圆坐标提升到实坐标，令 $u=x,\ v=z,\ w=y-\lambda x$。这是真正的局部坐标，因为逆是 $x=u,\ y=w+\lambda u,\ z=v$；其中 $A=\partial_u,\ B=\partial_v$。于是括号变为 $\{u,v\}=1$，且 $\{w,u\}=\{w,v\}=0$。坐标 Jacobiator 为零，秩为二，$w$ 就是局部非恒定的 Casimir。这个 $w$ 不一定能当成整个环面的实值函数。

每张叶包含从初始点沿 $A$、$B$ 作平移得到的所有点
$$
(x_0+t,\ y_0+\lambda t,\ z_0+s)\pmod{\mathbb Z^3},\qquad t,s\in\mathbb R.
$$
确实，$A=-X_v,\ B=X_u$ 在局部是 Hamilton 场，可把一段有限的平移在有限多个提升坐标片里分段实现。给定一个目标 $x$ 坐标，令 $t$ 取达到它的一个时间再加任意整数，则相应的 $y$ 坐标包含一个模 $1$ 的整数旋转轨道，其步长是 $\lambda$。证明它稠密的办法是：把 $0,\lambda,\ldots,N\lambda$ 的小数部分放入 $N$ 个长度为 $1/N$ 的区间，至少两点同区间。由于 $\lambda$ 无理，调整差的符号，得到某个非零整数倍 $\lambda$ 的小数部分 $0<\delta<1/N$。取 $0,\delta,\dots,\lfloor1/\delta\rfloor\delta$，它们都来自整数倍 $\lambda$，且把 $[0,1]$ 的每个点近似到误差小于 $\delta$。任取大的 $N$ 得稠密。再任意取 $s$ 调整 $z$，所以该叶在三维环面中稠密。任一全局光滑 Casimir 在一张叶上恒值，由连续性在其闭包即整个环面上恒值。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。** 用 $\{q,p\}=1$，速度场为 $X_F=-F_p\partial_q+F_q\partial_p$。所以
$$
X_f=-q^2\partial_q+2qp\partial_p,\qquad X_g=-2qp\partial_q+p^2\partial_p.
$$
它们的 Lie 括号在 $q$ 上取值 $X_f(-2qp)-X_g(-q^2)=-2q^2p-4q^2p=-6q^2p$，在 $p$ 上取值 $X_f(p^2)-X_g(2qp)=4qp^2+2qp^2=6qp^2$。另一方面 $\{f,g\}=f_qg_p-f_pg_q=3q^2p^2$，其速度是 $-6q^2p\,\partial_q+6qp^2\,\partial_p$，和直接计算一致。收缩标准形式，$\iota_{X_f}(dq\wedge dp)=-q^2\,dp-2qp\,dq=-df$，正是定理 2.2 的符号，而不是 $df$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。** 新运算的每点双向量就是原来非退化双向量乘 $a>0$，所以秩不变。记新运算为 $\{\cdot,\cdot\}_a$，则 $\{q_2,p_2\}_a=a$，并且 $\{p_2,p_1\}_a=\{p_1,q_2\}_a=0$。故
$$
J_a(p_1,q_2,p_2)=\{p_1,a\}_a=-2q_1(1+q_1^2),
$$
不是零函数，所以新运算并非 Poisson。失败的项正是外层括号对内层新出现的 $a$ 求导。若同一个缩放因子 $a$ 是原括号的 Casimir，那么 $\{f,a\}_0=0$，展开各项便有 $J_a=a^2J_0=0$。例题 2.4 使用两个不同尺度，但它们都只依赖横向的 Casimir $z$，且跨坐标对的基本括号为零，故外层坐标括号仍不会对尺度产生非零项；其坐标 Jacobiator 已在正文检验。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。** 因 $\{z,\cdot\}=0$，三个坐标的 Jacobiator 全为零，从而得到 Poisson 括号。当 $z\ne0$，$X_x=z^2\partial_y,\ X_y=-z^2\partial_x$ 处处独立，且两个常速度流在这个高度的平面上可移动到任意一点。因此这些平面是二维叶，且 $z\ne0$ 是秩二的正则区。在 $z=0$，每个 Hamilton 速度都为零，流的初值唯一性保证经过每个点的轨道都停在该点；这里的叶是单点。

若 $C$ 为 Casimir，则 $\{x,C\}=z^2\partial_y C=0$、$\{y,C\}=-z^2\partial_xC=0$。在 $z\ne0$ 两个偏导都为零，而偏导连续，所以在稠密开集 $z\ne0$ 上为零推出在整个空间都为零。故 $C(x,y,z)=C(0,0,z)$，是 $z$ 的光滑函数；反过来，任何这样的函数显然是 Casimir。在 $z=0$ 的每个邻域内都有秩二的点，不能选到同一常秩的邻域。若硬取 $k=0$ 套 (2.4)，会把邻域内的括号全判为零，与 $\{x,y\}=z^2$ 矛盾。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** 若 $a$ 在中心，则 $[a,dF_\mu]=0$ 对任意 $F,\mu$，由 (3.1) 得 $\{\ell_a,F\}=0$。反过来，若 $\ell_a$ 为 Casimir，对每个 $b$ 取 $F=\ell_b$，有 $\ell_{[a,b]}=0$。由于对偶空间中的线性泛函分离 $\mathfrak g$ 中的向量，得到 $[a,b]=0$，所以 $a$ 在中心。

若 $T:\mathfrak h\to\mathfrak g$ 是 Lie 代数同态、$F,G$ 是 $\mathfrak h^*$ 上的光滑函数，则链式法则和双对偶识别给
$$
d(F\circ T^*)_\mu=T(dF_{T^*\mu}).
$$
写 $\nu=T^*\mu$，应用 (3.1)，
$$
\{F\circ T^*,G\circ T^*\}_{\mathfrak g^*}(\mu)
=\mu([T dF_\nu,T dG_\nu])
=\mu(T[dF_\nu,dG_\nu])
=\{F,G\}_{\mathfrak h^*}(\nu).
$$
中间用的正是 $T$ 保持 Lie 括号。这就验证了拉回和 Poisson 括号交换。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** $[A,B]=C$，且 $C$ 与 $A,B$ 都交换。直接用矩阵乘法，
$$
\operatorname{Ad}_g A=A-bC,\qquad
\operatorname{Ad}_g B=B+aC,\qquad
\operatorname{Ad}_g C=C.
$$
逆矩阵中相应的两个平移参数为 $-a,-b$。由 (3.2) 得
$$
g\cdot(x,y,z)=(x+bz,\ y-az,\ z).
$$
若 $z\ne0$，用 $a,b$ 可任意改变 $x,y$，因此轨道是该高度的平面；若 $z=0$，作用固定每一点，轨道为单点。Lie–Poisson 基本括号为 $\{x,y\}=z$，且 $\{z,x\}=\{z,y\}=0$；由双导子公式知 $z$ 为 Casimir。在非零维轨道上，$X_x=z\partial_y,\ X_y=-z\partial_x$。$dx\wedge dy$ 在这两个向量上的值是 $z^2$，而 (3.4) 的辛形式在其上的值是 $z$，所以 $\omega=z^{-1}dx\wedge dy$。零维轨道上的二形式为零；在零维切空间中这仍满足非退化性定义。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 把 $a\in\mathbb R^3$ 送到反对称算子 $A_a:v\mapsto a\times v$。向量三重积公式给 $[A_a,A_b]=A_{a\times b}$，所以 Lie 括号是叉积。用欧氏内积识别对偶，(3.1) 便成为 $\{F,G\}(\nu)=\nu\cdot(\nabla F\times\nabla G)$。每个旋转 $g\in SO(3)$ 保持叉积，故 $\operatorname{Ad}_g A_a=A_{ga}$；由 (3.2) 和内积不变性，余伴随作用就是 $\nu\mapsto g\nu$。因此轨道是正半径球面及原点。

在 $\nu$ 选一组正向标准正交基 $(e_1,e_2,e_3)$，使 $\nu=r e_3$。由 (3.3)，$a^\#_\nu=\nu\times a$。所以 $(e_1)^\#_\nu=r e_2,\ (e_2)^\#_\nu=-r e_1$；外向面积形式在这一对向量上取值 $r^2$，因为其叉积为 $r^2 e_3$。另一方面 (3.4) 给 $\omega_\nu((e_1)^\#_\nu,(e_2)^\#_\nu)=\nu\cdot(e_1\times e_2)=r$。因此每点都有 $\omega=r^{-1}dA_r$，方向与外向面积一致。积分得 $\int_{S_r}\omega=r^{-1}4\pi r^2=4\pi r$。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 在 $(\mu_1,\mu_2)\in\mathfrak g_1^*\times\mathfrak g_2^*$，将任一函数的微分写成两分量。直和的 Lie 括号逐分量作用，因此
$$
\{F,G\}(\mu_1,\mu_2)=\mu_1([d_1F,d_1G])+\mu_2([d_2F,d_2G]).
$$
若一个函数只依赖第一因子，另一个只依赖第二因子，每个分量右边都有一个零输入，所以括号为零。共轭与余伴随作用也逐分量进行，因此轨道为两轨道的乘积；式 (3.4) 中的配对就是两个叶形式的拉回之和，没有跨因子项。秩相加，因为 $P$ 在这两个因子上分块对角。

对 $(\nu,x,y)$，第一因子的秩在 $\nu\ne0$ 为 $2$、在 $\nu=0$ 为 $0$，第二因子的秩在 $y\ne0$ 为 $2$、在 $y=0$ 为 $0$。故 $\nu\ne0$ 且 $y\ne0$ 时秩为 $4$，恰有一个非零条件成立时秩为 $2$，两个都不成立时秩为 $0$，与 $x$ 无关。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** $\{x,y\}=y$，所以 $X_x=y\partial_y,\ X_y=-y\partial_x$。从 $(x_0,y_0)$ 出发，$X_x$ 的流为 $(x_0,e^t y_0)$，$X_y$ 的流为 $(x_0-t y_0,y_0)$。给定目标 $(x_1,y_1)$，若 $y_0,y_1$ 同号且都非零，先沿 $X_x$ 流过 $\log(y_1/y_0)$，变成 $(x_0,y_1)$；再沿 $X_y$ 流过 $(x_0-x_1)/y_1$，就到达目标。若 $y=0$，两场都为零。最后直接算 Lie 括号：$[y\partial_y,-y\partial_x]=-y\partial_x$，恰等于 $X_y=X_{\{x,y\}}$。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解答。** 新坐标有光滑逆 $(x,y,z,w)=(q,p,e^p a,b+q)$。直接用给定括号算
$$
\begin{aligned}
\{q,p\}&=1,&
\{q,a\}&=-e^{-y}z+e^{-y}z=0,&
\{q,b\}&=0,\\
\{p,a\}&=0,&
\{p,b\}&=-1-(-1)=0.
\end{aligned}
$$
再算 $\{a,b\}=\{e^{-y}z,w-x\}$。由于 $\{y,w-x\}=0$，第一因子和 $w-x$ 的括号为零；而 $\{z,w-x\}=z$，故 $\{a,b\}=e^{-y}z=a$。新公式为标准辛平面和二维括号 $a\,\partial_a\wedge\partial_b$ 的直和。二维块满足 Jacobi，两块的坐标不相混合，所以全体满足 Jacobi。由可逆坐标变换的自然性，原运算也是 Poisson 括号。秩在 $a\ne0$ 时为四，在 $a=0$ 时为二；这正对应原图中的 $z=0$。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解答。** 在 $x>0$、靠近 $(1,0,0)$ 的区域，
$$
\frac{\partial q}{\partial x}=-\frac{y}{x^2+y^2},\qquad
\frac{\partial q}{\partial y}=\frac{x}{x^2+y^2}.
$$
于是 $\{q,p\}=\{q,z\}=(-y/(x^2+y^2))(-y)+(x/(x^2+y^2))x=1$。$c$ 是第一章半径平方 Casimir 减常数，故与 $q,p$ 作零括号。局部逆为
$$
(x,y,z)=\bigl(\sqrt{1+c-p^2}\cos q,\ \sqrt{1+c-p^2}\sin q,\ p\bigr),
$$
在 $1+c-p^2>0$、$|q|<\pi/2$ 的相应小邻域光滑，且确实恢复以 $(1,0,0)$ 为中心的坐标图。这是定理 4.2 的 $k=1$ 且横向一维、括号恒零的情形。在环境原点不但角坐标无定义，Poisson 秩也为零，所以那里整个邻域不可能有一对括号恒为 $1$ 的局部函数。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解答。** $ab\,\partial_a\wedge\partial_b$ 是二维 Poisson 括号，和独立的标准辛块作直和仍满足 Jacobi。若 $ab\ne0$，两块都非退化，秩四；若 $ab=0$，只剩 $(q,p)$ 块，秩二。

每个横向开象限与整个 $(q,p)$ 平面的积是连通的，所有 Hamilton 方向在其中张满切空间，所以每个可达类在这里开，连通性说明它就是一张叶。沿任一 Hamilton 场，横向速度满足 $\dot a=-ab\,f_b,\ \dot b=ab\,f_a$；在横向两轴的并集上，两个速度都为零，故每个给定的轴上点 $(a,b)$ 留下一张由 $q,p$ 平移互通的二维叶。流是局部微分同胚且两轴并集在反向流也不动于横向，故开象限中的轨道不能跨过坐标轴。Casimir 在秩四的稠密开集上微分为零，因而全空间上微分为零；连通性给它是常数。这里叶很多，但不能用非恒定光滑全局 Casimir 把它们分开。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解答。** 三个括号在原点都为零，因此 $\mathfrak k_0=T_0^*\mathbb R^2$。由 (4.5)，$[da,db]_0=d(a^j)|_0$。$j=1$ 时它等于 $da$，故是非交换的二维 Lie 代数；$j=2,3$ 时等于零，故两者都是二维交换 Lie 代数。三个张量的零集均为 $a=0$。

若局部微分同胚 $\Psi$ 固定原点，将 $(a,b)$ 送到 $(A,B)$，则 $\Psi_*\pi_j$ 在新坐标的系数为
$$
\bigl(a^j\det D\Psi(a,b)\bigr)\circ\Psi^{-1}(A,B).
$$
在零点处行列式不为零，而 $a\circ\Psi^{-1}$ 的一次项是非零线性函数 $\ell(A,B)$，因为 $D\Psi^{-1}$ 可逆。系数的最低次非零齐次项是非零常数乘 $\ell^j$，次数正好 $j$。消失阶在这种变换下不变，所以阶二和阶三的两种结构不可能互换。仅记住秩和线性 Lie 代数没有保留这项信息。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解答。** 由原括号，$X_Q=\partial_p+aF'(a)\partial_b$、$X_P=-\partial_q$，且 $\{Q,P\}=1$。两个时间为 $\tau$ 的流按 $(q,p,a,b)$ 坐标分别为
$$
(q,\ p+\tau,\ a,\ b+\tau aF'(a)),\qquad
(q-\tau,\ p,\ a,\ b).
$$
从任一点沿 $X_Q$ 回到 $P=0$ 需时间 $-p$，因此截面上的 $b$ 延为 $B=b-aF'(a)p$。这个式子与 $q$ 无关，故也不随 $X_P$ 变化；从截面先限制 $Q=0$ 再沿 $X_P$ 延拓，会得到同一个函数。

取 $A=a$。四个坐标 $(Q,P,A,B)$ 的逆是 $(q,p,a,b)=(Q-F(A),P,A,B+A F'(A)P)$，光滑且无附加局部条件。$A$ 也被两个场固定，所以所有辛、横向交叉括号为零。最后 $\{A,B\}=\{a,b\}-\{a,aF'(a)p\}=a=A$。整个变换把原给定的非线性 $Q$ 放进标准辛对，同时保留了横向的秩变化。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解答。** $C_{12}=\{q,p+a\}=1$，故 $C^{-1}$ 的上右元是 $-1$，下左元是 $1$。因为 $a$ 和两约束的括号全为零，$\{a,b\}_D=a$。对 $b$，原场为 $X_b=-a\partial_a$，约束导数行向量为 $(0,-a)$，乘 $C^{-1}$ 得到 $(-a,0)$。于是
$$
X_b^D=-a\partial_a+a\partial_p
$$
（因为 $X_{\phi_1}=X_q=\partial_p$）。它在 $q$ 上取零，在 $p+a$ 上取 $a-a=0$，正好沿约束面相切。面可用 $(a,b)$ 作坐标，诱导括号为 $a\,\partial_a\wedge\partial_b$，故 $a\ne0$ 时秩二，$a=0$ 时秩零。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解答。** 记 $h=1+2\lambda q_1$。因 $\{q_2-q_1^2,p_2-\lambda p_1\}=h$，Dirac 公式正好在 $h\ne0$ 的地方可用。$\{q_1,\phi_1\}=0,\ \{q_1,\phi_2\}=-\lambda$，$\{\phi_1,p_1\}=-2q_1,\ \{\phi_2,p_1\}=0$，所以
$$
\{q_1,p_1\}_D=1-\frac{2\lambda q_1}{h}=\frac1h.
$$
在图 $q_2=q_1^2,\ p_2=\lambda p_1$ 上，环境辛形式拉回为 $h\,dq_1\wedge dp_1$，非退化时确给相同的括号。取 $Q=q_1,\ P=h(q_1)p_1$，逆为 $q_1=Q,\ p_1=P/h(Q)$。有 $dQ\wedge dP=h\,dq_1\wedge dp_1$，所以在可用区域每一分支上它都是一组辛坐标。$h=0$ 时图仍光滑，但拉回形式在该处退化，不能把这个坐标改换延成跨过退化线的辛坐标。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解答。** 第一套约束的上右元为 $1$，第二套令 $h=1+q_1^2$，上右元为 $\{h q_2,p_2\}=h$，两套矩阵均处处可逆。对第一套，$p_1$ 与两个约束都作零括号，所以 $\{p_1,q_2\}_D=0$。

对第二套 $\psi_1=h q_2,\ \psi_2=p_2$，
$\{p_1,\psi_1\}=-h' q_2,\ \{\psi_2,q_2\}=-1,\ C^{12}=-1/h$，其余修正项为零，故
$$
\{p_1,q_2\}_D=0-(-h'q_2)(-1/h)(-1)=\frac{2q_1 q_2}{1+q_1^2}.
$$
若 $q_2\ne0$ 与 $q_1\ne0$，两结果确不同。在零水平集上，$q_2=0$，两者都为零；而且两套给那个子流形的全部诱导括号相同，因为共同的切空间与其余切消去子空间不变。定理没有说在同一零水平集外，两套约束的水平集及切向投影也相同。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解答。** $q_2$ 与零函数在超曲面 $N$ 上都限制为零，$\{q_2,p_2\}|_N=1$ 却不同于 $\{0,p_2\}|_N=0$，故简单限制依赖延拓。唯一约束的 $1\times1$ 括号矩阵为零，不能求逆。

若 $F$ 的 Hamilton 场相切，便有 $0=\{F,q_2\}|_N=-\partial_{p_2}F|_N$。每条 $p_2$ 直线连通，所以 $F|_N$ 只依赖于 $q_1,p_1$；反过来，这两个变量的任意光滑函数都可作与其余变量无关的适配延拓。两适配函数 $F,G$ 的环境括号限制到 $N$ 后，涉及 $q_2,p_2$ 的两项均消失，因为各自的 $p_2$ 偏导为零。剩下两个导数只沿 $q_1,p_1$，等于两个限制函数在该平面上的标准括号。这个结构来自约束面上沿 $p_2$ 方向不变的函数，不能据此给任意依赖 $p_2$ 的约束面函数套用 Dirac 公式。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解答。** 有 $C_{12}=\{q-s,p-t\}=1+s$，所以可用区域是 $s\ne-1$。因为 $\{s,\phi_1\}=0,\ \{s,\phi_2\}=-s$，$\{\phi_1,t\}=-s,\ \{\phi_2,t\}=0$，用 $C^{21}=1/(1+s)$ 得
$$
\{s,t\}_D=s-\frac{s^2}{1+s}=\frac{s}{1+s}.
$$
截面由 $(s,t)$ 参数化，故在 $s\ne0,-1$ 时秩二，在 $s=0$ 时秩零。对于 $s\ne0$，环境的辛形式是 $dq\wedge dp+s^{-1}ds\wedge dt$，且 $q=s,p=t$ 的截面拉回为 $(1+s^{-1})ds\wedge dt$，它在 $s\ne-1$ 时非退化，倒数系数为 $s/(1+s)$。在 $s=0$ 时环境 Poisson 秩已降到二，不存在这一四维邻域上的逆辛形式；但约束矩阵仍可逆，Dirac 括号在该点光滑且为零。这正说明公式不需要环境处处辛。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解。** $\rho(dx)=x\partial_y$、$\rho(dy)=-x\partial_x$，而 $[dx,dy]_\pi=dx$。用两边的乘积法则得
$$
[f\,dx,g\,dy]_\pi
=(fg+xg f_x)\,dx+xf g_y\,dy .
$$
故取锚得到 $-x^2 f g_y\,\partial_x+(xfg+x^2g f_x)\,\partial_y$。另一方面，
$$
[fx\partial_y,-gx\partial_x]
=fx\,\partial_y(-gx)\partial_x-(-gx)\partial_x(fx)\partial_y
=-x^2 f g_y\,\partial_x+(xfg+x^2g f_x)\partial_y.
$$
注意后一项也对 $fx$ 里的坐标 $x$ 求导，否则会漏掉 $xfg\,\partial_y$。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解。** 锚依次送 $dx,dy,dz$ 到 $\partial_y,-\partial_x,0$，故其核为 $dz$ 张成的线丛。$[dx,dz]_\pi=d\{x,z\}=0$，式 (6.3) 给
$$
[dx,f\,dz]_\pi=(\partial_y f)dz.
$$
而 $[a\,dz,b\,dz]_\pi=0$，因为基元括号与两个锚导数项都为零。所以核截面彼此作括号为零，与每个稳定 Lie 代数交换一致。但例如 $f=y$ 时 $[dx,y\,dz]_\pi=dz\ne0$，因此一般的核截面不是全体截面 Lie 代数的中心元素。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解。** 在原点锚为零，余切纤维全是稳定 Lie 代数。由式 (6.4) 与第一章坐标括号，
$$
[dx_1,dx_2]_0=dx_3,\quad
[dx_2,dx_3]_0=dx_1,\quad
[dx_3,dx_1]_0=dx_2;
$$
这是实三维叉积 Lie 代数，与 $\mathfrak{so}(3)$ 同构，特别不交换。在 $(r,0,0)$，锚是先将余向量按欧氏内积识别为向量再与 $(r,0,0)$ 左叉乘。核正是位置向量的方向，故由 $dx_1$ 张成、一维且交换。

$C$ 是 Casimir，故 $\rho(dC)=0$、$[dC,dx_i]_\pi=d\{C,x_i\}=0$。任一截面按 $dx_i$ 展开，式 (6.3) 既没有系数导数项也没有基括号项，于是 $dC$ 与所有截面的括号为零。这只断言一个特殊截面在中心，且它在原点的值为零；不限制原点的一般余向量，不能据此得到原点的稳定 Lie 代数交换。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解。** 锚的三个值是
$$
\rho(dx)=\partial_y-x\partial_z,\quad
\rho(dy)=-\partial_x,\quad
\rho(dz)=x\partial_x.
$$
式 (6.2) 的逐项计算本身不需要 Jacobi，所以这里仍有 $[dx,dy]_\pi=d1=0$，从而其锚为零。然而
$$
[\partial_y-x\partial_z,-\partial_x]=-\partial_z,
$$
所以锚不相容。

再用同一运算的 Leibniz 公式（其推导也不需要 Jacobi）：$[dy,z\,dz]_\pi=0$，因为 $[dy,dz]_\pi=d0=0$ 且 $\rho(dy)z=0$。又
$$
[z\,dz,dx]_\pi=z\,dx+x\,dz
$$
，因为 $[dz,dx]_\pi=dx$、$\rho(dx)z=-x$。于是
$$
J_\pi(dx,dy,z\,dz)
=[dy,z\,dx+x\,dz]_\pi=-dz.
$$
这里第一和第三项为零；在中间项里只有 $\rho(dy)x=-1$ 留下。故一形式运算的 Jacobi 确实失败，不只是锚检验失败。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解。** 对常向量 $\xi,\eta\in\mathfrak g$，把其对应的常一形式写成 $d\ell_\xi,d\ell_\eta$。第三章的线性括号与式 (6.2) 给
$$
[d\ell_\xi,d\ell_\eta]_\pi=d\ell_{[\xi,\eta]_{\mathfrak g}}.
$$
在常基上展开 $a,b$，用式 (6.3) 与反对称性，得到
$$
[a,b]_\pi(\mu)
=[a(\mu),b(\mu)]_{\mathfrak g}+
(db)_\mu\bigl(\rho(a)(\mu)\bigr)
-(da)_\mu\bigl(\rho(b)(\mu)\bigr).
$$
这里 $da,db$ 是从 $\mathfrak g^*$ 到 $\mathfrak g$ 的映射的通常微分；两份导数分别来自作用在第二、第一截面系数上的锚。

用全部线性坐标函数 $\ell_\eta$ 测试锚的值，得到 $\rho(d\ell_\xi)(\mu)\ell_\eta=\mu([\xi,\eta]_{\mathfrak g})$。这些微分张成 $T_\mu^*(\mathfrak g^*)$，所以稳定 Lie 代数是
$$
\{\xi\in\mathfrak g:\mu([\xi,\eta]_{\mathfrak g})=0
\text{ 对所有 }\eta\in\mathfrak g\}.
$$
对其中两个元素，在公式里两份锚值为零，纤维括号就是 $\mathfrak g$ 的原括号限制到这个子空间。其闭合也由命题 6.3 保证。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 题解。** 超曲面每点的余法空间由单个非零 $\alpha$ 张成。因 $\alpha(\rho\alpha)=\pi(\alpha,\alpha)=0$，$\rho\alpha$ 落在 $\ker\alpha=T_cC$ 中，所以超曲面余等向。对标准辛平面与 $C=\{q=0\}$，$N^*C$ 由 $dq$ 张成，$\rho(dq)=\partial_p$，故特征分布恰为整条直线的切空间。把整条直线投到一点的映射符合满浸没与连通纤维条件；约化函数只有常数，括号全为零。

尽管如此，$q$ 在 $I_C$ 中，而 $\{q,p\}=1$ 不在 $I_C$ 中。故 $I_C$ 不是整个 Poisson 代数的 Poisson 理想，不能对任意环境函数一律保括号地取商。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 题解。** 约束函数 $\phi=p_2-a(q_1)$ 的 Hamilton 向量场为
$$
X_\phi=-\partial_{q_2}-a'(q_1)\partial_{p_1}.
$$
它沿 $C$ 相切且处处非零，张成特征方向。用 $(q_1,p_1,q_2)$ 作 $C$ 的全局坐标，映射 $(q_1,p_1,q_2)\mapsto(q_1,P)$ 在 $p_1$ 方向有 $\partial P/\partial p_1=1$，故为浸没，也可通过取 $q_2=0$ 看出它满射。每根纤维上 $q_1$ 固定、$q_2$ 自由且 $p_1=P+a'(q_1)q_2$，是一条直线。$X_\phi$ 杀死 $q_1,P$，且非零，故张成此映射的核。

把辛形式拉到 $C$，有
$$
\omega_C=dq_1\wedge dp_1+dq_2\wedge a'(q_1)dq_1
=dq_1\wedge dP.
$$
最后一步中 $dP=dp_1-a'(q_1)dq_2-a''(q_1)q_2dq_1$，沿 $dq_1$ 的项不会贡献外积。由定理 7.5，约化辛形式为 $dq_1\wedge dP$，按本文符号得到 $\{q_1,P\}=1$。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 题解。** 独立的约束微分在 $C$ 上张成余法空间，所以只需检查每个 $\rho(d\phi_i)$ 被所有 $d\phi_j$ 消去；其测试值就是 $d\phi_j(\rho(d\phi_i))=\{\phi_i,\phi_j\}$。这给充要条件。

在题设的 $\mathbb R^6$ 中，约束面恰为 $p_1=p_2=0$。且 $\{\phi_1,\phi_2\}=-p_1$，沿约束面为零，故余等向，虽然这两个函数在环境里不处处交换。沿 $C$，
$$
X_{\phi_1}=-\partial_{q_1},\qquad
X_{\phi_2}=-\partial_{q_2}-q_1\partial_{q_1},
$$
其中完整的 $X_{\phi_2}$ 另有在 $C$ 上消失的 $p_1\partial_{p_1}$ 项。它们张成 $\partial_{q_1},\partial_{q_2}$ 的平面。同一对 $(q_3,p_3)$ 的点构成一个连通的二维纤维，故投到 $(q_3,p_3)$ 给出光滑约化。$dp_1,dp_2$ 的拉回均为零，所以约化辛形式为 $dq_3\wedge dp_3$，括号为 $\{q_3,p_3\}=1$。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 题解。** $\rho(dy)=-x\partial_x$，它沿 $y=0$ 相切，所以 $C$ 余等向。基本函数 $f(x,z)$ 恰满足 $x\,\partial_x f=0$。在 $x\ne0$ 时这给 $\partial_x f=0$，光滑性使导数在 $x=0$ 也为零；因此在每个固定 $z$ 的整条 $x$ 直线上常值，故 $f=F(z)$。反过来任何此类函数均基本。可直接用 $F(z)$ 作环境延拓，因 $z$ 为 Casimir，两两括号全为零。

$\mathcal D$ 在 $x\ne0$ 时秩为一、在 $x=0$ 时秩为零；浸没映射的微分的核在每点附近都有恒定维数，所以不可能有一个浸没映射的核正好是 $\mathcal D$。此处式 (7.2) 给出的代数仍存在；代数同构于零括号的 $C^\infty(\mathbb R_z)$，并不等于特征叶的空间就是这条光滑直线。投到 $z$ 会把正半轴、负半轴和原点这三张不同特征叶合到同一纤维里。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 题解。** $N^*C$ 由 $dq_2,dp_2$ 张成，锚将它们送到 $\partial_{p_2},-\partial_{q_2}$，不落在 $TC$。故 $C$ 不是余等向。也可直接看到 $q_2,p_2\in I_C$，却有 $\{q_2,p_2\}=1\notin I_C$，所以 $I_C$ 连对自身都不闭合，不能用式 (7.2) 的商来计算。

这两个约束的括号矩阵为 $\begin{pmatrix}0&1\\-1&0\end{pmatrix}$，可逆，符合第五章的第二类约束。此时环境辛形式的拉回是 $dq_1\wedge dp_1$，在 $C$ 上已经非退化；第五章的诱导结构因此给 $\{q_1,p_1\}_C=1$。等价地，$q_1,p_1$ 与两个约束都作零括号，所以 Dirac 修正式在这对函数上不改答。余等向约化是对原括号的基本函数取商、消去切于约束面的特征方向；本例则是先把偏离约束面的速度修正成切向速度，再在约束面上读取括号，没有要消去的非零特征切向方向。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 题解。** 用均匀密度 $\mu=|dx\,dy|$，式 (8.4) 给 $Z_\mu=-2x\partial_y$。由 $(1+x^2)\rho$ 必为正的常数，全部答案是 $\nu=C(1+x^2)^{-1}|dx\,dy|$，$C>0$。取 $h=-\log(1+x^2)$，则
$$
X_h=(1+x^2)h_x\partial_y=-2x\partial_y.
$$
所以 $Z_{e^h\mu}=Z_\mu-X_h=0$。若误用加号，两项反而同向，守恒检验也会失败。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 题解。** $Z=-2x\partial_y$，在 $x=0$ 上确实为零。若 $Z=X_h$，在 $x\ne0$ 时比较分量
$$
-x^2 h_y=0,\qquad x^2 h_x=-2x.
$$
所以 $h_y=0$、$h_x=-2/x$。跨越 $x=0$ 的开圆盘包含趋向零线内部点的序列，后一偏导沿序列无界，不可能是光滑函数的偏导。因此在任何这种圆盘上都无 $h$，尽管 $Z$ 在每个零秩点处的数值没有给出障碍。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 题解。** $\operatorname{ad}_H$ 在给定基中对角系数为 $0,a,b$；$\operatorname{ad}_E$ 只可能把 $H$ 送到 $-aE$，$\operatorname{ad}_F$ 只可能把 $H$ 送到 $-bF$，后二者的迹为零。因此均匀密度有 $Z=(a+b)\partial_h$。也可用 $\{h,e\}=ae$、$\{h,f\}=bf$ 算 $\partial_e(ae)+\partial_f(bf)=a+b$。若 $a+b=0$，Lebesgue 密度已不变；若 $a+b\ne0$，这个场在原点非零而 $\pi(0)=0$，由 (8.2) 无法通过换密度消去。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 题解。** 先选两个因子的参考正密度 $\mu_0,\nu_0$。在局部坐标中，$\pi_M+\pi_N$ 的混合分量为零，且每个块只依赖本因子；密度是两个系数的积。式 (8.1) 因而给乘积参考密度的模向量场为 $Z_{\mu_0}\oplus Z_{\nu_0}$。若因子各有不变密度，取其积便使两块均为零。

反过来，设某不变正密度为 $e^h(\mu_0\otimes\nu_0)$，并不要求 $h$ 分离。由 (8.2)，$X_h=Z_{\mu_0}\oplus Z_{\nu_0}$。固定一个 $n_0\in N$，乘积 Hamilton 场的 $M$ 分量在该切片上恰是 $X_{h(\cdot,n_0)}$。于是 $Z_{\mu_0}$ 由这个函数产生，$e^{h(\cdot,n_0)}\mu_0$ 即为不变密度。同样固定一个 $m_0\in M$，得到 $e^{h(m_0,\cdot)}\nu_0$。两份密度均光滑正值。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 题解。** 直接代入括号，
$$
\{f,g\}=x(f_x g_\theta-f_\theta g_x)
=-x\chi(x)\chi'(x)(\sin^2\theta+\cos^2\theta)
=-x\chi\chi'.
$$
先积 $\theta$ 得 $-2\pi\int_{\mathbb R}x\chi\chi'\,dx$。由 $2\chi\chi'=(\chi^2)'$，再分部积分，边界项因紧支撑为零，答案是 $\pi\int_{\mathbb R}\chi^2\,dx>0$。也可用 $Z=-\partial_\theta$ 代入 (8.3) 检查：$-gZ(f)=\chi^2\cos^2\theta$，对角变量积分也是 $\pi\chi^2$。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 题解。** 对给出的分量，有 $a-xa_x=x^2\cos\theta=xb_\theta$，所以 (9.3) 成立。$b_0=3$，而 $a_1\equiv2$ 的平均为 $2$；按定理 9.1，类由 $3\partial_\theta+2x\partial_x$ 代表。实际差值为
$$
-x^2\cos\theta\,\partial_x+x\sin\theta\,\partial_\theta
=X_{x\sin\theta},
$$
因为 $(x\sin\theta)_\theta=x\cos\theta$、$(x\sin\theta)_x=\sin\theta$。函数本身周期，所以此处没有额外的贴合问题。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 题解。** 有 $2a-xa_x=x\beta'(\theta)$ 与 $xb_\theta=x\beta'(\theta)$，故场是 Poisson 的。$b_0=\beta$、$b_1=4$、$\langle a_2\rangle=0$。Hamilton 场的 $b$ 分量从 $x^2$ 才起步，因此其加减不会改变 $b_0$；两份不同的 $\beta$ 给出不同的类，哪怕它们有相同圆周平均。这里留下的是整函数，不只是它的平均。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 题解。** 取 $a=\cos\theta-x^2,\ b=\cos\theta$。代入 (9.1) 得
$$
a-xa_x-xb_\theta=\cos\theta+x^2+x\sin\theta=k.
$$
所以 $X=a\partial_x+b\partial_\theta$ 便是一个原像。改成 $k+x$ 后，第 $1$ 个 Taylor 系数为 $\sin\theta+1$，其平均为 $1$。定理 9.2 判定这不是 Lie 导数的系数；也可直接看该系数若来自 $a-xa_x-xb_\theta$，只能是 $-b_0'$，积分必为零。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 题解。** 当 $m=3$ 时，保留 $k_0=1,k_1=\cos\theta$ 与 $\langle k_5\rangle=2$。因此系数 $k_*=1+x\cos\theta+2x^5$ 给出一个代表。余下系数为 $x^2\sin\theta+x^5\cos\theta$。取
$$
X=\tfrac13\sin\theta\,\partial_x-x^2\sin\theta\,\partial_\theta.
$$
这时 $a_x=0$、$b_\theta=-x^2\cos\theta$，故 $x^2(3a-xa_x-xb_\theta)=x^2\sin\theta+x^5\cos\theta$，正好等于差值。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 题解。** 式 (9.3) 及横向 Taylor 比较未改变，因此 $H^1$ 仍保留任意光滑的 $b_0,\ldots,b_{m-2}$ 和常数 $b_{m-1}$。它们同样有定理 9.1 给出的代表。减去代表后的场满足 $a=x^m A,\ b=x^m B$ 与 $A_x+B_\theta=0$。现在直接取
$$
f(x,\theta)=\int_0^x B(s,\theta)\,ds-\int_0^\theta A(0,u)\,du
$$
就有 $f_x=B,f_\theta=-A$；第二项不需要满足周期性。因此没有 $\langle a_m\rangle$ 那项，$H^1\cong (C^\infty(\mathbb R))^{\oplus(m-1)}\oplus\mathbb R$。

对 $H^2$，$k$ 的低次系数 $k_0,\ldots,k_{m-2}$ 仍必须为零，才能是 Lie 导数的系数。满足时写 $k=x^{m-1}G$。对任何 $G_m(\theta)$，在 $\mathbb R$ 上可令 $\alpha(\theta)=\int_0^\theta G_m(u)\,du$；将它放进定理 9.2 的公式，便构造了完整原像，所以没有二阶的平均障碍。于是 $H^2\cong(C^\infty(\mathbb R))^{\oplus(m-1)}$。特别在 $m=1$ 时，直条上的 $H^1=\mathbb R$、$H^2=0$。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 解。** 乘法图的参数化是 $(g,h)\mapsto(g,h,gh)$，其逆是在图上投影到前两个分量，故为嵌入。所给积辛形式拉回为 $\operatorname{pr}_1^*\Omega+\operatorname{pr}_2^*\Omega-m^*\Omega$。式 (10.1) 使之为零。由命题 10.1，若对象维数为 $n$，箭头维数为 $2n$，而 $\dim\mathcal G^{(2)}=4n-n=3n$，恰为积空间的半维，所以图是 Lagrange。反过来，图为 Lagrange 的各向同性条件使同一个拉回为零，这就是式 (10.1)。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 解。** 写箭头 $(x,y)$，形式为 $\omega_x\oplus(-\omega_y)$。由收缩方程，$X_{t^* f}(x,y)=(X_f(x),0)$，$X_{s^* f}(x,y)=(0,-X_f(y))$。让它们作用在任意另一个靶函数或源函数上，就分别得 $\{t^*f,t^*k\}=t^*\{f,k\}$、$\{s^*f,s^*k\}=-s^*\{f,k\}$ 与 $\{t^*f,s^*k\}=0$。单位在 $(x,x)$，其切向量为 $(v,v)$，而 $A_x$ 是 $(w,0)$ 的空间。因此 $I_x(w,0)(v)=-\omega_x(w,v)$，其锚是 $w$，符合 $\iota_{X_f}\omega=-df$。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 解。** 用 $q\in\mathbb R/\mathbb Z$ 表示角坐标，全局一形式 $dq$ 平凡化其余切丛。箭头商是 $(q,[p])\in S^1\times(\mathbb R/\mathbb Z)$，源、靶都为 $q$；在同一个 $q$ 上用模 $1$ 的加法，因而复合与选哪个代表无关。形式 $dq\wedge dp$ 在 $p\mapsto p+1$ 下不变，下降为非退化辛形式；在可复合对上 $dq\wedge d(p_1+p_2)=dq\wedge dp_1+dq\wedge dp_2$，故仍乘法。底括号为零，因为源和靶相同而分属相反符号。典范一形式在该变换下却变成 $p\,dq+dq$，并不不变，故它本身不下降。下降的是其负外微分。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 解。** 可复合对可重排成 $\mathcal G_1^{(2)}\times\mathcal G_2^{(2)}$；乘法在两因子各自进行，因此两条式 (10.1) 相加就是积的乘法等式。积上的二形式闭且非退化，所以是辛群胚。积的 Hamilton 场对只依赖一个箭头因子的函数仅在该因子非零；来自两个因子的函数交叉括号因此为零。同因子的靶拉回括号等于该因子底括号。局部在两个对象因子分别取坐标，这些坐标括号已确定整个底括号，由定理 10.2 的唯一性可知正是直和。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 解。** 互换源、靶后，新可复合对 $(g,h)$ 对应原可复合对 $(h,g)$，新乘法是原来的 $hg$。把式 (10.1) 沿交换因子的映射拉回，右端只是把两项交换，故 $\Omega$ 仍乘法。新靶是旧源；由定理 10.2 旧源反 Poisson，因此新底括号是旧底括号的负号。若再把 $\Omega$ 变为 $-\Omega$，乘法等式依然成立，而 Hamilton 场及总空间括号同时变号；两个负号相消，新底括号便与旧底括号相同。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 解。** 加法群的伴随作用平凡，所以 $(g,\mu)$ 是 $\mu$ 到自己的箭头，复合为 $(g+h,\mu)$。典范一形式为 $\theta=\sum_i\mu_i\,dg^i$，故 $\Omega=\sum_i dg^i\wedge d\mu_i$。在 $T^*(\mathbb R^n)^*$ 中取底点 $q=\mu$、协向量 $p=-g$（用双对偶自然识别），映射 $(g,\mu)\mapsto(\mu,-g)$ 把群胚乘法变为同纤维协向量加法，且拉回标准形式 $\sum_i d\mu_i\wedge d(-g^i)=\sum_i dg^i\wedge d\mu_i$，所以是辛群胚同构。只交换变量不加负号会变成反辛。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 解。** 若 $a=\theta^L_g(V)$，用路径 $g\exp(ta)$ 表示 $V$。其逆是 $\exp(-ta)g^{-1}=g^{-1}\exp(-t\operatorname{Ad}_g a)$，故 $\theta^L_{g^{-1}}(D_g\mathrm{inv}(V))=-\operatorname{Ad}_g a$。反演后的协向读数为 $g\cdot\mu$，因此
$$
(\mathrm{inv}^*\theta)_{(g,\mu)}(V,\dot\mu)
  =\langle g\cdot\mu,-\operatorname{Ad}_g a\rangle=-\langle\mu,a\rangle.
$$
这说明 $\mathrm{inv}^*\theta=-\theta$。取负外微分，得到 $\mathrm{inv}^*\Omega=-\Omega$。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 解。** 在 $q=(a,b),p=(p_a,p_b)$ 中设 $u_s=a p_a,v_s=a p_b$，$u_t=a p_a+b p_b,v_t=p_b$。由 $\{a,p_a\}=\{b,p_b\}=1$，其余不同坐标间为零，
$$
\{u_s,v_s\}=-a p_b=-v_s,\qquad
\{u_t,v_t\}=p_b=v_t .
$$
交叉项中，$\{u_s,u_t\}=\{u_s,v_t\}=\{v_s,v_t\}=0$ 由变量分离得到；同时 $\{v_s,u_t\}=a p_b-a p_b=0$。稳定条件是 $v/a=v$、$bv/a=0$。若 $v=0$，这两式对所有 $a>0,b\in\mathbb R$ 成立；若 $v\ne0$，它们分别要求 $a=1,b=0$，所以稳定群平凡。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 解。** 在叉积识别下，$SO(3)$ 的伴随作用是旋转；由欧氏内积不变，余伴随也同样作用在对应向量上。若有箭头，则 $\nu=g\mu$，必有 $|\nu|=|\mu|$。反过来，两个非零同长向量可以分别补成正向标准正交标架，送第一个标架到第二个的旋转就把 $\mu$ 送到 $\nu$；如果都为零，单位箭头即可。零点由所有旋转固定，稳定群为 $SO(3)$。非零点的稳定群恰由固定其轴向量、在正交平面内保持定向的旋转组成，同构于 $SO(2)$。源纤维为了固定 $\mu$ 只固定第二坐标，因此始终是整个 $SO(3)$，与稳定群大小不同。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 解。** 将两对切向量局部延拓成 $(a^L,\alpha)$、$(b^L,\beta)$，其中竖直分量常值。典范一形式在它们上的读数分别是 $\langle\mu,a\rangle$ 与 $\langle\mu,b\rangle$，且延拓的括号是 $([a,b]^L,0)$。由外微分定义，
$$
\Omega((a,\alpha),(b,\beta))
=\langle\beta,a\rangle-\langle\alpha,b\rangle+\langle\mu,[a,b]\rangle.
$$
若 $X_{s^*\ell_c}=(a,\alpha)$，收缩方程的右边对 $(b,\beta)$ 是 $-\langle\beta,c\rangle$。先让 $b=0$，得 $a=-c$；再让 $\beta=0$，得 $\alpha(b)=-\mu([c,b])$。所以 $X_{s^*\ell_c}(s^*\ell_d)=\alpha(d)=-\ell_{[c,d]}(\mu)$，准确给出源的反 Lie–Poisson 符号。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 题解。** 由第二章符号，$\pi=A^{-1}\partial_x\wedge\partial_y$，故 $[dx,dy]_\pi=d(A^{-1})=-A'/A^2\,dt$，由反对称性 $[dy,dx]_\pi=A'/A^2\,dt$。另 $s(\partial_x)=-A\,dy$、$s(\partial_y)=A\,dx$。由于 $A$ 只与横向 $t$ 有关，所有锚作用到 $A$ 都为零，所以 Leibniz 法则给
$$
[-A\,dy,A\,dx]_\pi=-A^2[dy,dx]_\pi=-A'\,dt.
$$
底上的两个坐标向量场交换，故这个结果正是式 (12.3) 的曲率项。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 题解。** 由 $\rho(dt)=0$ 且 $\mathcal L_Xdt=0$，式 (6.1) 给 $[s(X),b\,dt]_\pi=X(b)\,dt$。两个核截面锚都为零，双向量在两者上也为零，故 $[a\,dt,b\,dt]_\pi=0$。若 $b=b(t)$，所有叶切向导数都为零，所以它与任意截面的括号为零；若 $b$ 在某张连通叶上不恒定，则有一点某个叶切向导数非零，延拓出相应 $X$ 便得到非零括号。逐点核 Lie 代数交换与核截面都是中心元素不是同一件事。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 题解。** 原劈分曲率在 $L_{t_0}$ 上的积分为 $-A'(t_0)$，非零。任何新劈分的曲率只差一个 $d_L\nu$，其整张闭球面的积分为零，故新曲率不可能处处为零。局部若 $\omega_t=A(t)dx\wedge dy$，可取 $\nu_t=A'(t)x\,dy$，则 $d_L\nu_t=A'(t)dx\wedge dy$，恰好抵消 $-A'(t)dx\wedge dy$。局部坐标上的修正没有凭空给出全局一形式。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 题解。** 旧余法基 $dt$ 与 $d\tau$ 的关系是 $dt=(h'(t))^{-1}d\tau$。因此同一个曲率余法量从 $-\partial_t\omega_t\,dt$ 变成
$$
-\frac{\partial_t\omega_t}{h'(t)}\,d\tau
=-\partial_\tau(\omega_{h^{-1}(\tau)})\,d\tau .
$$
给球面上积分，其标量在新基下等于 $-A'(t)/h'(t)$，作为一形式则仍为 $-A'(t)dt$。$h'$ 若为负，标量随基变号，但这一形式本身不变。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 题解。** 原曲率为 $-\cos(2\pi x)dx\wedge dy$。在整个环面上，余弦在一个周期上的积分为零，所以周期为零。取全局周期一形式
$$
\nu=\frac{\sin(2\pi x)}{2\pi}\,dy .
$$
它的 $d_L\nu=\cos(2\pi x)dx\wedge dy$，故曲率在新劈分下为零。原来的 $\omega_t$ 确实在每个 $\cos(2\pi x)\ne0$ 的点随 $t$ 改变，只是这个导数作为二形式在叶上是正合的，故没有此项周期障碍。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 题解。** 对 $A=2+t^4$，导数是 $4t^3$。取 $t_j=1/(j+2)$，其导数非零却趋到零，定理 13.3 排除光滑积分。对 $A=t$，开区间 $(1,2)$ 上导数恒为 $1$，无法取到这样的序列；故此定理不排除它，也没有直接证明它可积。该定理给的是由趋零非零周期导致的障碍，而不是其全体例子上的充分判据。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 题解。** $h$ 在区间上的实提升可取 $k\theta$，所以 $\int_{S^1}h^*\vartheta_H=k$。按 $q_S=q_Nh$，北半球边界的定向给总曲率积分 $\int(q_N^*\Theta-q_S^*\Theta)=-k$。若写 $q_N=q_Sh^{-1}$，则 $q_N^*\Theta-q_S^*\Theta=(h^{-1})^*\vartheta_H$，其积分仍是 $-k$。不能只把跃迁函数改为逆函数而仍沿用原来“北减南”的等号右侧符号。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 题解。** 零属于任何指数核，因此单凭零周期不能区分 $\mathbb R$ 与圆群。事实上取箭头 $(y,x,h,t)$，源为 $(x,t)$、靶为 $(y,t)$，复合 $(z,y,k,t)(y,x,h,t)=(z,x,k+h,t)$，得到球面配对群胚与 $H$ 的逐叶乘积。单位取 $h=0,y=x$，逆交换 $x,y$ 并取 $-h$，所有结构光滑。源纤维的右不变场在靶坐标和 $H$ 坐标中由 $(X(y,t),a(y,t))$ 给出，$H$ 中的场按群平移。因 $H$ 交换，括号是 $([X,Y],Xb-Ya)$，锚是 $X$。这与 $A'=0$ 的式 (12.3) 相同，故无论 $H=\mathbb R$ 或某个圆群，都是该余切 Lie 代数丛的积分。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 题解。** 令 $Z=\{t\in J:A'(t)=0\}$，它因连续性而相对闭。假设使 $Z$ 非空且不等于 $J$；由 $J$ 连通，$Z$ 不能也是开集。取 $t_*\in Z$ 的相对边界点，从补集选 $t_j\to t_*$。于是 $A'(t_j)\ne0$，又由连续性趋到 $A'(t_*)=0$。这就是定理 13.3 的序列，不要求 $t_*$ 是零点集的孤立点。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 题解。** 赤道跃迁函数的实提升头尾差等于 $\int h^*\vartheta_H$。由式 (13.2)，此数为 $-2\ell$，除以圆群周长 $\ell$ 得绕数 $-2$。若稳定群为 $\mathbb R$，指数核为 $\{0\}$，闭回路的实提升头尾同点，所以积分只能是零；命题 13.2 排除这个非零周期。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解。** 两个切分量在相加时抵消。Cartan 公式给 $\mathcal L_X\beta-\iota_Xd\beta=d(\beta(X))$，另一项同理为 $d(\alpha(Y))$，故对称部分的和是 $(0,d\langle a,b\rangle)$。在实线的例子里，$\mathcal L_{\partial_x}(x\,dx)=dx$，而 $d(x\,dx)=dx\wedge dx=0$，所以 $[a,b]_{\rm D}=(0,dx)$、$[b,a]_{\rm D}=(0,0)$，的确不反对称。但这两截面没有共处于同一各向同性子丛：它们的配对是 $x$。若两截面属于各向同性子丛，其配对恒为零，微分也就为零。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解。** $F$ 秩二，$F^\circ$ 由 $dz-x\,dy$ 张成，所以直和纤维秩三；其中的纯余切分量均消去所有切分量，图内配对为零，故极大各向同性。取 $X=\partial_x$、$Y=\partial_y+x\partial_z$，两者都在 $F$ 内，所以 $(X,0),(Y,0)$ 都是合法截面。但
$$
[(X,0),(Y,0)]_{\rm D}=(\partial_z,0),
\qquad
(dz-x\,dy)(\partial_z)=1.
$$
括号的切分量已经离开 $F$，因此不封闭。叶向二形式取零并不能替代分布的可积性；此处连供它“逐叶闭”的叶都还没有。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解。** 对 $\alpha=u\,dx+v\,dy+w\,dz$，令 $X=A\partial_x+C\partial_y$。方程 $\iota_X(e^z dx\wedge dy)=-\alpha|_F$ 化为 $e^z(A\,dy-C\,dx)=-u\,dx-v\,dy$，故
$$
\rho\alpha=e^{-z}(u\partial_y-v\partial_x),\qquad
\{x,y\}=e^{-z},\qquad \{x,z\}=\{y,z\}=0.
$$
纯余切部分是 $F^\circ=\operatorname{span}(dz)$。因为每张叶为 $z$ 固定的平面，叶向二形式自动闭，(14.5) 给的是 Dirac 结构且能从余切输入写成图。环境外微分等于 $e^z dz\wedge dx\wedge dy$，在存在横向参数 $z$ 的三维空间不为零；它限制到所有叶均为零，命题 14.2 本来就没有要求环境二形式闭。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解。** 两个图截面分别是 $(\partial_x,0)$ 和 $(\partial_y,-x\,dz)$。由 (14.2) 得切分量为零、一形式分量是 $\mathcal L_{\partial_x}(-x\,dz)-\iota_{\partial_y}d0=-dz$。图内切分量为零时一形式也必须为零，所以 $(0,-dz)$ 不在该图中。另一方面 $d\omega=dx\wedge dy\wedge dz$，故 $\iota_{\partial_y}\iota_{\partial_x}d\omega=dz$；(14.4) 中减去这一项，与直接计算的符号一致。坏的是封闭条件，图的各向同性仍成立。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解。** 三个图截面是 $(z\partial_y,dx),(-z\partial_x,dy),(0,dz)$。两个有速度的截面之间，向量场括号为零，因为两者都不对系数 $z$ 求出非零导数；一形式分量是 $\mathcal L_{z\partial_y}dy=d(z)=dz$，故结果是第三个截面。各坐标 Jacobiator 为零（所有内括号非零时是 $\pm z$，而 $z$ 与每个坐标的括号均为零），按第一章的坐标检验，双导子的 Jacobiator 在每个输入上都是导子，因此坐标检查足以说明它是 Poisson 双向量。$z\ne0$ 时切投影秩二，纯余切部分是 $\operatorname{span}(dz)$；$z=0$ 时切投影为零，纯余切部分是整个余切空间。图在两种情况下均是三维，因为余切投影始终可逆。在 $z=0$，余切括号 $[dx,dy]_\pi$ 仍等于 $d\{x,y\}=dz$，保存了括号在横向的一阶变化。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解。** $\rho(dq)=\partial_p$、$\rho(dp)=-\partial_q$；与 $B=b\,dq\wedge dp$ 收缩后分别是 $-b\,dq$ 和 $-b\,dp$，故 $G_B=(1+b)I$。变换子空间为 $\{(\rho\alpha,(1+b)\alpha)\}$，也可写作 $\{(X,-(1+b)\iota_X(dq\wedge dp))\}$。当 $b\ne-1$，用第二分量重新参数化，得到 $\{q,p\}_B=1/(1+b)$；形式是闭的，确为 Poisson 括号。$b=-1$ 时第二分量恒为零，但第一分量仍可任取，是纯切空间。零 Poisson 括号则每个余切输入都给零速度，图是纯余切空间，两者完全不同。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解。** 原锚送 $dx,dy,dz$ 分别到 $z\partial_y,-z\partial_x,0$。因此 $B^\flat\rho$ 在前两个方向乘 $-z h(z)$，在 $dz$ 方向为零；$G_B$ 在前两个方向乘 $1+z h(z)$，在 $dz$ 方向为恒等。可逆区域为 $\{1+z h(z)\ne0\}$，其上
$$
\pi_B=\frac{z}{1+z h(z)}\,\partial_x\wedge\partial_y .
$$
当 $h(z)=z$，分母 $1+z^2>0$，所以新括号全局存在；$dB=dz\wedge dx\wedge dy$ 不为零，但切投影的维数至多二，故 (15.3) 成立。当 $h(z)=1$，恰在 $z=-1$ 失去余切图表示；那一片上两维叶向形式相互抵消，纯切核出现。$B$ 此时是闭的，变换子空间全局仍是 Dirac 结构。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解。** 对 $\alpha=u\,dx+v\,dy+w\,dz$，原锚给 $\rho\alpha=u\partial_y-v\partial_x$，所以 $B^\flat\rho\alpha=-v\,dz$，这不是零算子。但 $dz$ 在原锚的核内，故 $(B^\flat\rho)^2=0$，于是
$$
G_B^{-1}=I+B^\flat\rho,\qquad
G_B^{-1}\alpha=u\,dx+v\,dy+(w-v)\,dz.
$$
再次作用 $\rho$，$dz$ 的改变被完全消去，得到 $\rho_B=\rho$。从叶向看也是如此：$B=dx\wedge dz$ 限制到每个 $z$ 常值平面为零，虽改变了图的参数写法，却没有加到任何叶的辛形式上。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解。** 变化后的二形式为 $dq_1\wedge dp_1+(1+q_1)dq_2\wedge dp_2$，在指定开集确实非退化，$G_B$ 可逆。双向量图给坐标括号 $\{q_1,p_1\}_B=1$、$\{q_2,p_2\}_B=(1+q_1)^{-1}$，混合括号为零。取三元组 $(p_1,q_2,p_2)$，只有第一项可能非零，Jacobiator 为
$$
\{p_1,\{q_2,p_2\}_B\}_B
=-\partial_{q_1}(1+q_1)^{-1}
=(1+q_1)^{-2}.
$$
故失败的是 Jacobi，即 (15.3) 的 $dB|_F=0$；这里 $F$ 是全切空间，而 $dB=dq_1\wedge dq_2\wedge dp_2\ne0$。可逆只决定它是不是一个双向量的图，不保证这个双向量是 Poisson 的。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解。** 可取 $\eta=(\varepsilon/2\pi)\sin(2\pi x)\,dy$；系数周期为一，所以在环面上整体有定义，且 $d\eta=B$。路径上的系数 $1+\tau\varepsilon\cos(2\pi x)>0$，故一直非退化。定义
$$
\psi(x,y)=\left(x+\frac{\varepsilon}{2\pi}\sin(2\pi x),\ y\right)\pmod{\mathbb Z^2}.
$$
第一个分量在 $x$ 增加一时也增加一，且导数严格正，所以作为圆周映射是微分同胚。直接求导有 $\psi^*\omega=(1+\varepsilon\cos(2\pi x))\,dx\wedge dy=\omega+B$。这张图从带变换后形式的环面映往原来的环面，与命题里要求 $\varphi_1^*(\omega+B)=\omega$ 的方向相反；其逆正好完成命题的拉回任务（不必认定它等于某个给定的含时流）。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解。** 在 $b$ 基底内，第一对坐标的双向量系数是 $a(\theta)$，所以 $\omega=(dx/x)\wedge d\theta/a(\theta)$，其余留为 $d\theta/a(\theta)$。取局部实函数 $\Theta(\theta)=\int_{\theta_0}^\theta a(s)^{-1}\,ds$；它导数非零，是局部坐标，且 $\omega=(dx/x)\wedge d\Theta$。若 $\theta$ 是模 $1$ 坐标且 $a$ 是周期非零函数，$1/a$ 连续而同号，故其周期积分 $\int_0^1 ds/a(s)$ 非零。于是 $\Theta(\theta+1)$ 与 $\Theta(\theta)$ 相差这个非零值，不能下降为一个全局实函数，尽管其微分已经是全局的一形式。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解。** 普通秩在 $x\ne0$ 时为四，在 $x=0$ 时为二。普通顶外幂为 $2x^2\partial_x\wedge\partial_\theta\wedge\partial_q\wedge\partial_p$，沿法向是二阶零。提升到 $b$ 基底后，第一块变成 $x(x\partial_x)\wedge\partial_\theta$，在 $b$ 纤维的零层上仍为零，故 $b$ 秩仍为二。一个光滑坐标变换会将定义函数乘非零因子，并将外幂的坐标体积框架乘非零 Jacobian，均不改横向消失阶数。由于（16.4）的顶外幂是一阶零，本题结构不能用那种局部坐标表达。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解。** 水平方向有 $d_Z\alpha=x\,dq\wedge dp=x\partial_x\beta$ 和 $d_Z\beta=0$，所以闭。顶外幂系数相对于 $2(dx/x)\wedge d\theta\wedge dq\wedge dp$ 是 $1+x$，在给定范围内不为零。积分原始形式是 $\gamma=xq\,dp$。令 $\Phi(x,\theta,q,p)=(x,\theta,(1+x)q,p)$，有光滑逆，且在 $x=0$ 是恒等。对冻结的 $\omega_0=(dx/x)\wedge d\theta+dq\wedge dp$，
$$
\Phi^*\omega_0=\frac{dx}{x}\wedge d\theta+(1+x)dq\wedge dp+q\,dx\wedge dp=\omega .
$$
这给出的是将冻结形式拉回原形式的方向；若要像正文那样将 $\omega$ 拉回 $\omega_0$，应改用 $\Phi^{-1}$。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解。** 原数据是 $\alpha_0=d\theta$、$\beta_0=dq\wedge dp$，归一场 $R=\partial_\theta$。由于 $dx/x=dx'/x'-dq$，新数据为 $\alpha'_0=d\theta$、$\beta'_0=dq\wedge(dp-d\theta)$。若一个向量满足 $d\theta(R')=1$ 且落在 $\beta'_0$ 的核，就必须有 $dq(R')=0$ 及 $dp(R')=1$，故 $R'=\partial_\theta+\partial_p$。在叶内 $d\theta=0$，所以那项 $-dq\wedge d\theta$ 始终读不出来；叶内形式相同并不能规定如何沿法坐标延拓数据，也不能选定此归一场。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解。** $b$ 顶外幂系数依旧是 $1+x$，所以在 $|x|<1/2$ 仍非退化。但 $d_b\omega=dx\wedge dq\wedge dp$ 不为零。倒数括号有 $\{x,\theta\}=x$、$\{q,p\}=(1+x)^{-1}$，交叉括号为零。因此
$$
\{\theta,\{q,p\}\}+\{q,\{p,\theta\}\}+\{p,\{\theta,q\}\}
=-x\partial_x (1+x)^{-1}=\frac{x}{(1+x)^2}.
$$
缺掉的是由 $xq\,dp$ 提供的 $d_Z\alpha=x\,dq\wedge dp$；没有它，式（16.2）中 $x\partial_x\beta$ 无法抵消。这个例子里的反演在两侧都做得出来，失败发生在 Jacobi 条件，而不是矩阵可逆性。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解。** 零集由 $x_0=0,x_1=1/2$ 两个圆组成，系数在两处的导数分别是 $2\pi$ 与 $-2\pi$，所以零都横截。以各自的局部实法坐标 $s=x-x_j$ 写逆为 $(ds/s)\wedge (s\,dy/\sin(2\pi(x_j+s)))$。取 $s\to0$ 得余留分别为 $dy/(2\pi),-dy/(2\pi)$。$H_{\rm dR}^2(T^2)$ 一维，两圈的 $H_{\rm dR}^1$ 一共两维，故 $H_b^2$ 三维。余留在两个圈上的周期分别为 $1/(2\pi)$ 与 $-1/(2\pi)$，虽然相加为零，但作为两个独立圈上的测试均不为零。由（17.1）它们不可能是一个 $b$ 恰当形式的余留。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解。** 两者的余留均为 $d\theta$，因为两只截断在零附近都是一。差 $S_1(d\theta)-S_0(d\theta)=(\chi_1-\chi_0)(dx/x)\wedge d\theta$ 支撑在领圈的正侧并远离赤道，是光滑普通二形式。把 $S^2$ 定向为在此领圈上同 $dx\wedge d\theta$，它的积分是
$$
\int_0^\epsilon\frac{\chi_1(x)-\chi_0(x)}{x}\,dx\cdot\int_{\mathbb R/\mathbb Z}d\theta>0.
$$
若此差恰当，封闭球面上的 Stokes 定理将使积分为零。所以换截断可以改变一个有固定余留的代表的普通上同调分量；余留映射本身并未改变。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解。** 可取 $\vartheta=m\theta_1\bmod1$，归一场是 $R=m^{-1}\partial_{\theta_1}$。纤维由 $\theta_1=j/m$ 的 $m$ 个环面组成，分别以 $j=0,\ldots,m-1$ 标号；返回映射把分支 $j$ 送到 $j+1\bmod m$，且保持 $\theta_2,\theta_3$。沿底圆绕行把所有分支串成一个循环，故总空间可以连通，不需要单张纤维连通。这里的实际周期群是 $m\mathbb Z$，将一形式除以 $m$ 后得到另一个圆周投影，其纤维才是单个环面。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解。** 若 $\lambda=p/q$，两个坐标圈要求 $c,c p/q$ 均为整数，因此正的 $c$ 恰是 $q$ 的正整数倍。取 $c=q$，投影为 $\vartheta=q\theta_1+p\theta_2\bmod1$。互素使整数行向量 $(q,p)$ 可补成行列式一的二维整数矩阵（用 Bézout 恒等式造第二行），这就是二维环面的可逆坐标变换。投影在新坐标下是第一坐标，因此纤维是连通的二维环面，也就是闭叶。若 $\lambda=\sqrt2$，由两坐标周期，非零整数 $c$ 若满足 $c\sqrt2\in\mathbb Z$ 就会使 $\sqrt2$ 成为有理数，矛盾。叶在此情形按正文的无理斜率计算稠密，并且不是闭的纤维。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解。** 若它是奇异层分支，余留 $\alpha$ 是处处非零的闭一形式。给定 $H_{\rm dR}^1(Z)=0$ 就有 $\alpha=df$。紧性保证 $f$ 在某处达到最大值；由于 $Z$ 没有边界，在该点 $df=0$。这是矛盾。圆周的 $H_{\rm dR}^1$ 不为零，因此论证不排除圆周。事实上，$(-1,1)\times S^1$ 上 $(dx/x)\wedge d\theta$ 是一个直接存在的 $b$ 辛模型，余留 $d\theta$ 的周期非零。

</div>

## 第十八章

<div data-mb-solution="ch18-sol01" data-mb-for="ch18-ex01">

**解。** 换成 $\widetilde X=\partial_x+W$ 后，$U=\widetilde X\wedge A+(B-W\wedge A)$，第二项仍纯切向。因二者在 $\nu_Z$ 中代表同一个法向 $\overline{\partial_x}$，商像都是 $\overline{\partial_x}\otimes A(0)$，不受提升影响。若商为零，局部法线生成元非零，遂有 $A(0)=0$，故存在光滑切向多向量 $\widehat A$ 使 $A=x\widehat A$；例如逐个系数用 $A(x)-A(0)=x\int_0^1(\partial_xA)(tx)\,dt$。此时 $U=(x\partial_x)\wedge\widehat A+B$，正是 $b$ 基底表达。

</div>

<div data-mb-solution="ch18-sol02" data-mb-for="ch18-ex02">

**解。** 利用第九章的坐标公式，或逐项对 $\pi=x\partial_x\wedge\partial_\theta$ 取 Lie 导数，可得 $D(f(\theta)\partial_x)=f(\theta)\partial_x\wedge\partial_\theta$；另可能出现的 $[\ f(\theta)\partial_x,\partial_\theta\ ]=-f'(\theta)\partial_x$ 与法向重复作外积，贡献为零。对一般 $X=a\partial_x+b\partial_\theta$，有 $DX=(a-xa_x-xb_\theta)\partial_x\wedge\partial_\theta$。如果 $X$ 是 Poisson 场，$DX=0$，限制到 $x=0$ 就给 $a(0,\theta)=0$，所以场在奇异层上切向。

</div>

<div data-mb-solution="ch18-sol03" data-mb-for="ch18-ex03">

**解。** 由局部模型，$D\partial_x=\partial_x\wedge\partial_\theta$，且 $D\partial_q=\mathcal L_{\partial_q}\pi=0$。因此 $D(\partial_x\wedge\partial_q)=\partial_x\wedge\partial_\theta\wedge\partial_q=U$，所以 $D^2=0$ 自动给 $DU=0$。$U$ 的法向系数在 $Z$ 不为零，故 $U$ 本身不属于 $C_b^3$；但它在普通 Poisson 上同调中为零。这个例子说明“不是用 $b$ 基底写出的张量”并不等于“不能将它的类写进 $b$ 复形”。

</div>

<div data-mb-solution="ch18-sol04" data-mb-for="ch18-ex04">

**解。** 用 $\pi^\sharp$ 的定义，在 $x\ne0$ 算得 $\mathcal P(dx/x)=\partial_\theta$、$\mathcal P(d\theta)=-x\partial_x$，两式光滑延到零层。外积映成 $\partial_\theta\wedge(-x\partial_x)=x\partial_x\wedge\partial_\theta$。对第一条一形式，余留是常数 $1$，在 $H^0(Z)$ 非零；第二条是一份普通闭形式，沿圆周积分非零，在 $H^1_{\rm dR}(I\times S^1)$ 非零。它们的外积的余留为 $d\theta$，在 $H^1(Z)$ 非零，所以在 $H_b^2$ 非零。上一章的余留分裂以及本章 $\mathcal P$ 的同构遂给出三项所述的 Poisson 类。

</div>

<div data-mb-solution="ch18-sol05" data-mb-for="ch18-ex05">

**解。** 任一双向量在二维都是闭的，而对 $\pi=x^2\partial_x\wedge\partial_\theta$，每个 $D(a\partial_x+b\partial_\theta)$ 的双向量系数都是 $x(2a-xa_x-xb_\theta)$。它在零层消失；任一 $b$ 双向量换成普通基底也含因子 $x$。所以令 $U=\partial_x\wedge\partial_\theta$，其在零层的系数是一，不可能与 $b$ 双向量相差恰当项。商微分计算中，$D\partial_x=2x\partial_x\wedge\partial_\theta$ 在商里为零，不再产生 $T\wedge$ 那一项。用第十八章的收缩就不能得到恒等的反交换式。

</div>

## 第十九章

<div data-mb-solution="ch19-sol01" data-mb-for="ch19-ex01">

**解。** 这里 $g=2,m=3$，第十八章的分裂与曲面的普通 Betti 数给 $\dim H_\pi^0=1$、$\dim H_\pi^1=2\cdot2+3=7$、$\dim H_\pi^2=1+3=4$。再高次数没有多向量，所以为零。二阶空间中除了普通曲面二阶类的一维，其余三维由三条圈上的 $H^1(Z_i)$ 余留给出。普通二形式看成 $b$ 二形式时余留为零；再加上任意 $b$ 恰当形式只使余留变动一个恰当的一形式，所以不能代表具有任一非零余留周期的二阶类。

</div>

<div data-mb-solution="ch19-sol02" data-mb-for="ch19-ex02">

**解。** 在 $x=0$ 取抬起的局部法坐标 $x$。$\sin(2\pi x)=2\pi x+O(x^3)$，故余留为 $(2\pi)^{-1}dy$，周期 $1/(2\pi)$。在 $x=1/2$ 取 $u=x-1/2$，$\sin(2\pi x)=-2\pi u+O(u^3)$，故余留为 $-(2\pi)^{-1}dy$，周期 $-1/(2\pi)$。参数项 $a\,dx\wedge dy$ 是普通形式，不改余留。但是 $\omega_a-\omega_b=(a-b)dx\wedge dy$ 的普通积分为 $a-b$；其余留为零，按分裂该普通积分也是所比较的面积差。若 $a\ne b$，两个 $b$ 类不同，定理 19.1 排除了所述同位。

</div>

<div data-mb-solution="ch19-sol03" data-mb-for="ch19-ex03">

**解。** $d_b\eta=f'(\theta)d\theta\wedge(dx/x)$，所以
$$
\omega_t=(1-t f'(\theta))(dx/x)\wedge d\theta,\qquad
V_t=\frac{f(\theta)}{1-t f'(\theta)}\partial_\theta .
$$
后式收缩给 $-f(\theta)dx/x$，符合 Moser 方程。对角坐标选实提升，以 $\theta(0)=\theta_0$ 记初值，流由
$$
\theta(t)-t f(\theta(t))=\theta_0
$$
给出：对该式求导，得 $(1-tf'(\theta))\dot\theta=f(\theta)$。映射 $\theta\mapsto\theta-t f(\theta)$ 的导数严格正，且它与平移一交换，故在实线上可逆，模一后也给微分同胚。所有时刻 $x$ 都不动，角坐标按这一全局式变化，故不会逼到开区间的边界，非紧性无碍。

</div>

<div data-mb-solution="ch19-sol04" data-mb-for="ch19-ex04">

**解。** 在共同的小坐标区取 $\Phi_t(x,\theta)=(x-t,\theta)$；其微分恒等，所以把 $\pi_t$ 拉回后，系数是 $(x-t)+t=x$，得到 $\Phi_t^*\pi_t=\pi$。一阶导数 $U=\partial_x\wedge\partial_\theta$ 恰等于 $D\partial_x=\mathcal L_{\partial_x}\pi$，所以是一阶坐标变化的恰当类。实际拉回的生成场是 $-\partial_x$，其 Lie 导数正好抵消 $U$。对 $t\ne0$，$\Phi_t$ 把原来的 $Z=\{x=0\}$ 送到 $\{x=-t\}$，而不是自身，因此这不是固定奇异集类型的同位。它说明普通 Poisson 复形允许先改变奇异集位置再校正。

</div>

<div data-mb-solution="ch19-sol05" data-mb-for="ch19-ex05">

**解。** $\sin(2\pi(x+1/2))=-\sin(2\pi x)$，而 $dx,dy$ 不变，故 $\psi^*\omega_0=-\omega_0$。$\psi$ 交换两个圈，仍把 $Z$ 送到自身。对原来的圈分别以 $y$ 递增做同一标号定向，$-\omega_0$ 上的两个余留周期各变号，从 $(1/(2\pi),-1/(2\pi))$ 变成 $(-1/(2\pi),1/(2\pi))$。故两者 $b$ 类不同，不能通过自恒等起且全程固定 $Z$ 集合的同位实现拉回。直接沿平移从恒等走到 $\psi$，虽是曲面的普通同位，却会在中间时刻把圈移走，不符合条件。

</div>
