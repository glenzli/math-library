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

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

由 $\{x,y\}_1=x$，得到 $[\xi,\eta]=\xi$。对任意 $f$，$\rho_\xi f=x\partial_y f$，$\rho_\eta f=-x\partial_x f$。因此在 $x^a y^{m-a}$ 上，

$$
 \rho_\xi(x^a y^{m-a})=(m-a)x^{a+1}y^{m-a-1},\qquad
 \rho_\eta(x^a y^{m-a})=-a x^a y^{m-a}.
$$

$a=m$ 时第一项读为零。两者都保持总次数，且对括号的验证例如是 $[x\partial_y,-x\partial_x]=x\partial_y=\rho_\xi$。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

若首个非零项次数为 $k\ge2$，切于恒等的坐标变化有 Jacobian $I+O_{\ge1}(x)$。对双向量施加两个 Jacobian 并以逆坐标代入系数时，其 $k$ 次项只会乘两个恒等线性因子，且代入 $x=y+O_{\ge2}(y)$ 在次数 $k$ 的首项上不变。因此该项被保留。例如张量 $x^2\partial_x\wedge\partial_y$ 的二次项非零而线性项为零，不能切于恒等地化成零。即使允许其他可逆线性项，它也只能对首项施加可逆的线性坐标变换，不能把非零项变成零。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

取 $D(\xi)=-x^2,D(\eta)=-y^2/2$，则 $x\partial_yD(\eta)=-xy$，且 $(x\partial_x-1)D(\xi)=-x^2$。故 $\delta D$ 刚好抵消原 $C=x^2+xy$。直接置 $u=x-x^2,v=y-y^2/2$，有

$$
 \{u,v\}=(x+x^2+xy)(1-2x)(1-y)
        =x-x^2+O_{\ge3}=u+O_{\ge3}.
$$

逆坐标切于恒等，三阶及以上的余项放回新坐标仍从三阶起。这个二次改动并没有声称清掉所有高次项。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

将定义代入一次微分，

$$
 (\delta D)(\xi,\eta)=
 (\rho_\xi\rho_\eta-\rho_\eta\rho_\xi-\rho_{[\xi,\eta]})Q=0.
$$

这是由线性 Poisson 的 Jacobi 恒等式给出的表示性质。若采用 $X_Q f=\{Q,f\}_1$ 为 Hamilton 导数，则 $D(\xi)=\{\ell_\xi,Q\}_1=-X_Q\ell_\xi$。它描述 Hamilton 变换在线性坐标上的相反方向的无穷小改动，确实不在这一阶产生括号改变量。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

用 $x+V_m(x)+O_{\ge m+1}$ 代入 $U_m$。每个改动项至少把一个一次因子替成 $m$ 次因子，产生的最低次数是 $(m-1)+m=2m-1\ge m+1$。所以复合到 $m$ 次等于 $x+U_m+V_m$，逆到 $m$ 次等于 $x-U_m$。更高次的坐标修正不会再动这个喷流，因此逐次构造中，任意固定喷流在有限步后锁定，最后形成一列相容的有限喷流。这正确定了形式幂级数。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

取 $u=x/(1+x),v=y$。在 $x=0$ 附近，$u_x=1/(1+x)^2$，所以

$$
 \{u,v\}=\frac{x+x^2}{(1+x)^2}=\frac{x}{1+x}=u.
$$

且 $u(0)=0,u_x(0)=1$，两坐标的 Jacobian 在原点为恒等。由逆函数定理是实际坐标，而非仅有一个形式改动。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

因 $\{x+y,y\}=(x+y)e^y=u e^y$，取 $w=1-e^{-y}$，则 $w_y=e^{-y}$，给 $\{u,w\}=u$。原点处 $du=dx+dy,\ dw=dy$ 线性无关，因此确是局部坐标。前章方法每次只清楚描述一个有限阶改动，形式极限不自动收敛；这里给出一张明确的解析坐标图，并且等式是邻域内的实际等式。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

原半径 $r=\sqrt C$，映射 $y=x/(1+C)$ 保持方向，其新半径为 $\tilde r=r/(1+r^2)$。其导数为 $(1-r^2)/(1+r^2)^2$，在原点附近严格为正，但过 $r=1$ 后变为负。事实上 $r$ 和 $1/r$（$r>0,r\ne1$）给相同的新半径。在同一方向上二者映成同一点，所以不能全局取单值逆。原点处的 Jacobian 为恒等，局部线性化仍完全成立。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

对 $x\ne0$，每次对 $e^{-1/x^2}$ 求导仍是它乘一个 $1/x$ 的多项式。指数衰减快于任何 $1/|x|$ 的幂，故这些导数在趋于 $x=0$ 时都趋于零；逐阶延拓并用差商即可核对在 $x=0$ 的导数为零。因此所有 Taylor 系数为零。可是每个原点邻域都含 $x\ne0$ 的点，那里张量秩为二；实际微分同胚在每点的可逆微分保持张量的秩，不可能把那些点都送到秩处处为零的括号。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

两个相应的线性函数 $\ell_\xi=u,\ell_\eta=v$ 在第一阶括号 中是 Casimir，故 $\rho_\xi=\rho_\eta=0$ 且 $[\xi,\eta]=0$。于是任意一次余链都满足 $(\delta D)(\xi,\eta)=0$。另一方面原二次项在此对上为 $u^2\ne0$；根据第 20 章首个高次项公式，任何切于恒等的形式坐标均不能消掉它。若存在任意线性项的形式同构把整个括号送到其线性部分，则该线性项自身已在线性次满足相同的同构等式，即为目标线性括号的线性自同构。和它的逆复合便得到一个切于恒等的形式同构，矛盾。因此线性化无论允许哪种可逆线性起始项都不可能。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**练习 22.1 解。** 坐标括号只有 $\{x,y\}_s=1+sf$ 和 $\{z,w\}_s=1$。单独 $\pi_1$ 的 Jacobiator 在不同坐标三元组上总为零，因为它只对 $x,y$ 求导。对组合，含 $x,y,z$ 或 $x,y,w$ 的三元组分别给 $\{z,1+sf\}_s=s\partial_w f$ 与 $\{w,1+sf\}_s=-s\partial_z f$；其余两类含 $z,w$ 的三元组对常数作括号，故为零。于是相容当且仅当 $\partial_z f=\partial_w f=0$ 处处成立，亦即局部只随 $x,y$ 变。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**练习 22.2 解。** 选 $H_1=(q_1^2+q_2^2)/2$、$H_2=(q_1^3+q_2^3)/3$、$H_3=(q_1^4+q_2^4)/4$。每项有 $dH_k=q_1^k\,dq_1+q_2^k\,dq_2$，因 $\rho_0dq_i=\partial_{p_i}$、$\rho_1dq_i=q_i\partial_{p_i}$，三次递推成立。$\rho_0dH_2=q_1^2\partial_{p_1}+q_2^2\partial_{p_2}$，所以 $q_i$ 不动、$p_i(t)=p_i(0)+tq_i(0)^2$。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**练习 22.3 解。** 两双向量系数常，任意常系数线性组合的坐标括号也常，故对任意三个坐标的 Jacobiator 为零。锚作用为 $\rho_0 dz=0,\ \rho_1 dz=-\partial_y,\ \rho_0 dx=-\partial_y,\ \rho_1 dx=0$。选 $H_1=x$，四个值代入（22.4）都满足边界与递推。也可直接算 $(\rho_1-t\rho_0)(t\,dz+dx)=-t\partial_y+t\partial_y=0$，所以 $C(t)=tz+x$。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**练习 22.4 解。** 在二维，任何光滑双向量的 Jacobiator 是交错三导子，故自动为零，包括 $(1+sx)\pi_0$。若能找 $H_1$，利用 $\rho_0$ 可逆，等式 $\rho_0dH_1=x\rho_0dy$ 强制 $dH_1=x\,dy$。但 $d(x\,dy)=dx\wedge dy$ 在任一点都非零，而 $d(dH_1)=0$，所以没有任何点的邻域能继续这条链。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**练习 22.5 解。** 把 $C(t)$ 按系数写成（22.4）的形式。最高次项为 $-\rho_0dH_0=0$，可逆性推出 $dH_0=0$。再由中间各项 $\rho_0dH_{k+1}=\rho_1dH_k$ 归纳得所有 $dH_k=0$，连通性使它们都是常数。在例 22.4 的两个模式上，$H_0=q_1+q_2$，有 $\rho_0dH_0=\partial_{p_1}+\partial_{p_2}\ne0$；所以 $C(t)=tH_0+H_1$ 的锚像中，$t^2$ 系数非零。这个 $H_0,H_1$ 仍满足中间的递推，因而是一条非平凡链，不是一个多项式 Casimir。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**练习 23.1 解。** 因 $\rho_1=f\rho_0$，$N=f\,\mathrm{Id}$。展开
$$
[fX,fY]=f^2[X,Y]+fX(f)Y-fY(f)X,
\quad
[fX,Y]+[X,fY]=2f[X,Y]-Y(f)X+X(f)Y.
$$
代入（23.2），$f^2[X,Y]$ 的总系数为 $1-2+1=0$，两个含导数的项也消去。因此 $T_N=0$，只需 $\rho_0$ 可逆，不需 $f$ 不为零。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**练习 23.2 解。** 相对于原来的 $x,y$ 和 $z,w$ 两块，$N$ 在第一块为零，在第二块为 $x\,\mathrm{Id}$。于是 $NX=0,NY=x\partial_z$；$[NX,NY]=[NX,Y]=[X,Y]=0$，而 $[X,NY]=\partial_z$。由（23.2）得 $T_N(X,Y)=-N\partial_z=-x\partial_z$，在 $x\ne0$ 处非零。这与原来组合的混合 Jacobi 项不消失一致。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**练习 23.3 解。** 取 $p_i=v_i+v_i^3/3$，则 $dp_i=(1+v_i^2)dv_i$，且 $dq_i=du_i$。故标准式 $\omega_0=\sum_i dq_i\wedge dp_i$ 成立，每对坐标变换可逆，因为 $\partial p_i/\partial v_i>0$。在新坐标中 $N$ 分别乘 $q_1,q_2$，所以
$$
\pi_0=\partial_{q_1}\wedge\partial_{p_1}+\partial_{q_2}\wedge\partial_{p_2},\qquad
\pi_1=q_1\partial_{q_1}\wedge\partial_{p_1}+q_2\partial_{q_2}\wedge\partial_{p_2}.
$$
这也验证了原数据确来自相容笔：各二维块的系数不依赖另一块。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**练习 23.4 解。** 由 $dH_k=\sum_j \lambda_j^k d\lambda_j$，系数阵是
$$
\begin{pmatrix}1&1&1\\\lambda_1&\lambda_2&\lambda_3\\
\lambda_1^2&\lambda_2^2&\lambda_3^2\end{pmatrix}.
$$
第二、三列各减第一列，并提出 $\lambda_2-\lambda_1,\lambda_3-\lambda_1$；剩余二阶子式为 $\lambda_3-\lambda_2$，故行列式是三项之积。在 $d\lambda_2=0$ 的一点，尽管数值的三特征值仍可互异，三个 $dH_k$ 都落在 $d\lambda_1,d\lambda_3$ 的线性包中，故最多两维。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**练习 23.5 解。** $\pi_1=\partial_{q_1}\wedge\partial_{p_1}+2\partial_{q_2}\wedge\partial_{p_2}$，和 $\pi_0$ 的所有常系数组合仍有常系数，所以相容。谱函数 $H_k=(1+2^{k+1})/(k+1)$ 全为常数，谈不上独立。但 $q_1,q_2$ 的微分独立，两个双向量都只在同一块的位置和动量之间配对，故 $\{q_1,q_2\}_0=\{q_1,q_2\}_1=0$。

</div>

## 第二十四章　乘法双向量与 Lie 双代数

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

伴随作用平凡，右平移为恒等坐标，故 (24.2) 要求双向量的唯一系数是光滑加法函数。由 (24.3) 其导数恒定，故 $\pi=(ax+by)\partial_x\wedge\partial_y$，其中 $a,b$ 任意；这种公式也直接满足乘法。在二维 Jacobi 三向量恒零。若 $(a,b)\ne(0,0)$，在直线 $ax+by=0$ 上秩零，每点成叶；其余秩二，两个开半平面分别连通且各自成叶。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

左平移的两个基场为 $H^L=\partial_t$、$E^L=e^t\partial_b$。式 (24.5) 分别取值 $e^t\alpha H\wedge E$、$e^t\beta H\wedge E$，因此
$$
 \Theta=(\alpha e^t\,dt+\beta\,db)H\wedge E,\qquad
 P=(\alpha(e^t-1)+\beta b)H\wedge E .
$$
它在单位元取零且导数是 $\delta$；由公式可直接代入 (24.2)，因为 $e^{t+u}-1=(e^t-1)+e^t(e^u-1)$，平移量也按相同乘法组合。右不变基的外积为 $\partial_t\wedge\partial_b$，所以 $\pi$ 是上式的系数乘此外积。因流形二维，全为 Poisson。任意乘法场的导数只可能由 $\alpha,\beta$ 描述，故没有漏掉其他场。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

加法圆柱的 $\operatorname{Ad}$ 平凡，因此 $\Theta=(a\,d\theta+b\,ds)e_\theta\wedge e_s$；这里 $d\theta$ 是圆上从覆盖坐标下传的全局一形式。沿一次绕环的积分是 $a\,e_\theta\wedge e_s$，故必要条件为 $a=0$。此时 $\Theta$ 有原函数 $bs\,e_\theta\wedge e_s$，所以存在唯一乘法场 $bs\,\partial_\theta\wedge\partial_s$。若 $b\ne0$，其零集合是 $s=0$ 的圆；若 $b=0$，张量恒零。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

曲线 $g\exp(tX)$ 在逆映射下成为 $\exp(-tX)g^{-1}$，所以 $d\iota_g\circ dL_g=-dR_{g^{-1}}$，在二阶外幂上的负号平方为一。式 (24.1) 对 $gg^{-1}$ 给
$$
 (L_g)_*\pi_{g^{-1}}=-(R_{g^{-1}})_*\pi_g .
$$
再选择 $\pi_g=(L_g)_*Q$ 表示它的左平移模型，其中 $Q=(L_{g^{-1}})_*\pi_g$。因左右平移可交换，上一等式右侧为 $-(L_g)_*(R_{g^{-1}})_*Q$，故 $\pi_{g^{-1}}=-(R_{g^{-1}})_*Q=-\iota_*\pi_g$。既然 $\iota$ 微分是可逆的，$\pi_g=0$ 当且仅当 $\pi_{g^{-1}}=0$，整个零集合在取逆下保持。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

伴随作用平凡，$\Theta$ 是常系数形式，积分得
$$
 \pi=x_1\,\partial_{x_1}\wedge\partial_{x_2}
      +x_2\,\partial_{x_2}\wedge\partial_{x_3}.
$$
它的系数线性，故乘法成立。坐标括号为 $\{x_1,x_2\}=x_1$、$\{x_2,x_3\}=x_2$、$\{x_3,x_1\}=0$。Jacobi 和只剩 $\{x_1,x_2\}=x_1$ 一项，不恒零。命题 24.2 判定的是乘法，不要求所给 $\delta$ 的对偶括号满足 Jacobi；后一条件在定理 24.3 中才另外加上。

</div>

## 第二十五章　余边界 Poisson–Lie 张量

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

二维 Lie 代数上的任一双向量是 $r=\lambda H\wedge E$。伴随作用给 $\operatorname{Ad}_{(t,b)}r=e^t r$，所以 $P_r=\lambda(e^t-1)H\wedge E$。与题中公式先在 $t=0$、任意 $b$ 比较，得到必要条件 $\beta=0$；再取 $t\ne0$，得到 $\lambda=\alpha$。反过来这一 $r$ 给出的 $\pi_r$ 正是 $\beta=0$ 的张量。因此 $\beta\ne0$ 的 Poisson–Lie 结构并不是余边界。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

$P_r(g)=\operatorname{Ad}_g r-r$ 总满足群余循环式，因而乘法成立。由于 $[H,E+Z]=E$，
$$
 [r,r]=2E\wedge H\wedge(E+Z)=-2H\wedge E\wedge Z.
$$
伸缩 $t$ 的伴随作用在此顶次外积上乘 $e^t$，所以它并不固定，命题 25.1 排除 Poisson 性。坐标上用 $H^L=\partial_t,E^L=e^t\partial_b,Z^L=\partial_s$ 与 $H^R=\partial_t+b\partial_b,E^R=\partial_b,Z^R=\partial_s$，式 (25.1) 成为 $(e^t-1)\partial_t\wedge\partial_b-b\partial_b\wedge\partial_s$。于是 $\{t,\{b,s\}\}+\{b,\{s,t\}\}+\{s,\{t,b\}\}=-(e^t-1)$，确实不恒零。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

$[r,r]=2[H,E]\wedge H\wedge E=0$，故三角型。从 $\delta_r(X)=[X,H]\wedge E+H\wedge[X,E]$ 算得
$$
 \delta_r(H)=2H\wedge E,\quad \delta_r(E)=0,\quad
 \delta_r(F)=2F\wedge E=-2E\wedge F.
$$
设对偶基为 $h,e,f$，逐个与 $H,E,F$ 配对，得到 $[h,e]_\delta=2h$、$[h,f]_\delta=0$、$[e,f]_\delta=-2f$。例如 $[e,f]_\delta(F)=-2$ 来自最后一条余括号，另外两项配对都为零。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

该部分满足 $d=1/a$，可用 $a\in\mathbb R\setminus\{0\}$、$b\in\mathbb R\setminus\{0\}$ 作坐标。由 (25.3)，$\{c,\cdot\}$ 在 $c=0$ 上为零，辛方向切于曲面；同时 $\{a,b\}=-ab$ 非零，故方向张满曲面的二维切空间。辛叶也不能越过 $b=0$，因为那里会与 $c=0$ 一起落入秩零点；在这一曲面内 $a=0$ 又不可能。因此由 $a,b$ 各自符号确定的四个连通分量就是四片叶。取 $p=\log|a|$、$q=-\log|b|$，则 $\{p,q\}=-\{a,b\}/(ab)=1$。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

若 $\pi_r=0$，则等价地 $\operatorname{Ad}_g r=r$。从 $\bigwedge^2\mathfrak{sl}_2$ 到 $\mathfrak{sl}_2$ 的映射 $X\wedge Y\mapsto[X,Y]$ 是伴随等变的，并把三基 $H\wedge E,H\wedge F,E\wedge F$ 分别送到 $2E,-2F,H$，所以可逆。于是 $r$ 的像被所有 $\operatorname{Ad}_g$ 固定，求导即落入 Lie 代数中心；从基的交换表可见该中心为零。因此 $r=0$。共轭 $C_h$ 是群自同构，在单位元的微分为 $\operatorname{Ad}_h$，它与左右平移都以 $g\mapsto C_h(g)$ 的方式交换，故 $(C_h)_*\pi_r=\pi_{\operatorname{Ad}_h r}$。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**26.1** $\delta=0$ 使 $[\alpha,\beta]_*=0$，因而双括号为 $[X+\alpha,Y+\beta]=[X,Y]+\operatorname{ad}_X^*\beta-\operatorname{ad}_Y^*\alpha$，自然配对为 $B(X+\alpha,Y+\beta)=\beta(X)+\alpha(Y)$。对偶分量内部括号为零，与任一原变量的括号仍在对偶分量，故是阿贝尔理想。原和对偶分量均只与另一侧可能非零配对，内部限制为零，而直和互补。这就是对应的 Manin 三元组。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**26.2** $[H,h]=E$、$[H,e]=-H-e$、$[E,h]=0$、$[E,e]=h$，以及 $[H,E]=E$、$[h,e]=h$。计算

$$
J(H,E,e)=[E,e]+[h,H]+[H+e,E]
=h-E+(E-h)=0.
$$

第三项用了 $[e,H]=H+e$。这里两个原分量和一个对偶分量都真实参与了 Jacobi 的抵消。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**26.3** 令对偶基为 $x,y,z$，则 $[x,y]_*=z$、$z$ 中心，故对偶也是 Heisenberg Lie 代数。然而 $\delta([X,Y])=X\wedge Y$，而右边 $\operatorname{ad}_X\delta(Y)-\operatorname{ad}_Y\delta(X)=0$，所以余循环失败。应用定理证明中的恒等式，

$$
B(J(X,Y,x),y)=(X\wedge Y)(x,y)=1,
$$

因此直和上的反对称括号不满足 Jacobi。也可直接算，这个例子中 $[Y,x]=0$、$[X,x]=0$、$[Z,x]=Y$，所以 $J(X,Y,x)=Y$，与上述配对相同。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**26.4** 原代数所有括号与伴随作用都为零，余循环条件的两边都为零。任何给定的对偶 Lie 括号均可取对偶得到 $\delta$ 并形成双代数。混合括号是 $[X,\alpha]=-\operatorname{ad}_\alpha^*X$，所以原分量 $\mathfrak g$ 内部阿贝尔且与整个双的括号仍留在原分量，是阿贝尔理想；双可视作对偶 Lie 代数作用于原分量的半直积。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**26.5** 令 $C=(A^{-1})^*$，则 $(C\alpha)(AX)=\alpha(X)$，故直和映射保持自然配对。原括号由 $A$ 保持；对偶括号也由 $C$ 保持，因为

$$
[C\alpha,C\beta]_{*,\mathfrak h}(AX)
=\delta_{\mathfrak h}(AX)(C\alpha,C\beta)
=\delta_\mathfrak g(X)(\alpha,\beta)
=(C[\alpha,\beta]_{*,\mathfrak g})(AX).
$$

由于 $AX$ 遍历 $\mathfrak h$，两余向量相等。将 $\mathfrak h$ 的双括号通过 $A\oplus C$ 搬回后，分别在两个分量上与原括号一致且自然配对不变，故由命题26.1 的混合括号唯一性，混合部分也必相同。直和映射遂为保持配对的 Lie 代数同构。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**27.1** 原代数括号全零，因此余伴随作用为零，余切半直积本身为阿贝尔 Lie 代数。任意反对称 $r$ 均有 $[r,r]=0$，图由命题27.1 互补各向同性，且阿贝尔代数的每个线性子空间都在括号下封闭。恢复的 $\delta_r(X)=\operatorname{ad}_Xr=0$，相应对偶括号也为零。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**27.2** 由第二十五章约定直接算 $[r,r]=2[U,V]\wedge U\wedge V$。因 $U,V$ 独立，这个三向量为零当且仅当 $[U,V]$ 位于二者的线性张成内。反对称性使一切这二维空间内部括号都是 $[U,V]$ 的倍数，所以该条件又等价于二维空间为 Lie 子代数。用定理27.2 即得图闭合判据。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**27.3** $[X,Z]=0$，故 $[r_1,r_1]=0$，图闭合；$[r_2,r_2]=2Z\wedge X\wedge Y\ne0$，所以图不闭合。令 $x,y,z$ 是对偶基，对 $r_2$ 有 $Rx=Y$、$Ry=-X$。相应两个图向量的括号原分量为 $[Y,-X]=Z$，对偶分量为 $\operatorname{ad}_Y^*y-\operatorname{ad}_{-X}^*x=0$，因为所有原括号都为中心 $Z$ 的倍数，而 $x,y$ 在 $Z$ 上为零。所得 $Z+0$ 非零且为纯原分量，不属于图。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**27.4** $Rh=cE,Re=-cH$，图基为 $cE+h,-cH+e$。按公式 $[h,e]_r=\operatorname{ad}_{cE}^*e-\operatorname{ad}_{-cH}^*h=c h$。而 $[Rh,Re]=[cE,-cH]=c^2 E=R(c h)=R[h,e]_r$；两基自括号皆零，双线性和反对称性说明它确对全部余向量保持括号。两个图基的括号因此为 $c^2E+ch=c(cE+h)$，也直接显示闭合。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**27.5** 将配对展开，

$$
B(T_r(X+\alpha),T_r(Y+\beta))
=B(X+\alpha,Y+\beta)+\beta(R\alpha)+\alpha(R\beta)
=B(X+\alpha,Y+\beta).
$$

最后两个项因反对称性相消；$T_r(0+\alpha)=R\alpha+\alpha$，所以它将原对偶分量搬到图。其逆映射为 $T_{-r}$，故是保持配对的线性同构。但在 $[H,E]=E$ 的仿射代数上取三角 $r=H\wedge E$，由于原 $\mathfrak g^*$ 在余切半直积中阿贝尔，$T_r[h,e]_0=0$；另一方面 $[T_rh,T_re]_0=[E+h,-H+e]_0=E+h\ne0$。所以 $T_r$ 一般不是余切 Lie 代数的自同构，即使它将一个 Lie 子代数送到另一个 Lie 子代数也不够。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

旧二次矩阵为 $Q=\begin{pmatrix}2&1\\1&3\end{pmatrix}$，行列式是 $5$。因此正规形系数为 $\sqrt5$，环带的对数增长系数为 $2\pi/\sqrt5$。代入 $x=u/2,y=v$ 后，还要将双向量系数乘以坐标 Jacobian $2$：新系数是 $u^2+2uv+6v^2+u^3/4$，二次矩阵为 $\begin{pmatrix}1&1\\1&6\end{pmatrix}$，行列式仍是 $5$。若忘掉 Jacobian，所得行列式会错误地缩小。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

$c=1$，代入各次齐次项得
$$
\chi=\alpha x+\beta y+\tfrac12\gamma r^2,\qquad
X_t=-\frac{\alpha x+\beta y+\gamma r^2/2}
{1+t(\alpha x+\beta y+\gamma r^2)}(x\partial_x+y\partial_y).
$$
分母在充分小邻域内对 $t\in[0,1]$ 一致远离零；分子为 $O(r)$，乘径向场后各分量为 $O(r^2)$。因此 $X_t(0)=0$ 与 $DX_t(0)=0$。流在零点恒固定，其微分满足线性变分方程 $\frac{d}{dt}D\Phi_t(0)=DX_t(0)D\Phi_t(0)=0$，初值为恒等，故时间一的微分仍为恒等。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

取 $R(r)=r\exp(\kappa r^2/(2c))$。这使
$$
c\,d(\log R)=c\,\frac{dr}{r}+\kappa r\,dr=(c+\kappa r^2)\frac{dr}{r},
$$
故保持角度后得到所需形式。平面上这就是 $z\mapsto \exp(\kappa |z|^2/(2c))z$，不是在角坐标 $\theta$ 中作有分支的操作。它在零点光滑且微分为恒等，故在小圆盘内确实为局部微分同胚。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

按本书的 Hamilton 场号，$X_H(x)=-\lambda r^2y$、$X_H(y)=\lambda r^2x$，即 $X_H=\lambda r^2\partial_\theta$。于是半径 $r>0$ 的轨道周期为
$$
T(r)=\frac{2\pi}{\lambda r^2}=\frac{\pi}{\lambda H}.
$$
两条能量圆 $0<H_0<H_1$ 之间的面积为 $(2\pi/\lambda)\log(r_1/r_0)=(\pi/\lambda)\log(H_1/H_0)$；对 $H_1$ 求导就是那条圆的周期。靠近零点时，轨道的欧氏长度按 $r$ 缩小，速度的模却按 $r^3$ 更快趋零，所以二者比值按 $r^{-2}$ 发散。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

$x^2-y^2$ 的零集是两条过原点的交叉直线 $x=y$、$x=-y$，一个足够小圆盘的秩二部分被它们分成四个扇区。正定二次模型只在原点为零，穿孔小圆盘的秩二部分连通。Poisson 胚的等价微分同胚保持秩，尤其把局部零集双向送到局部零集，所以不可能把一对交叉线送成一个孤立点；各扇区的局部连通区别也随之保留。线性项为零的条件没有记下这些二阶信息。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

此时 $a_0=1$、$a_*=1+\rho s$、$R(s)=\kappa$，所以 $F(s)=\kappa s$。令 $a_t=1+\rho s+t\kappa s^2$，则
$$
X_t=-\frac{\kappa s^2}{2a_t}\,(x\partial_x+y\partial_y).
$$
面积形式为 $(r^{-3}+\rho r^{-1}+\kappa r)\,dr\wedge d\theta$。固定外半径后，内半径趋零时得到 $\pi\varepsilon^{-2}+2\pi\rho\log(1/\varepsilon)+O(1)$。最后一项的径向积分在零可积，所以 $\kappa$ 不贡献发散系数。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

有 $a_0=2$、$\rho=-5$，正规形式为 $(2-5s^2)\,ds\wedge d\theta/(2s^3)$。差函数为 $a-a_*=3s+7s^3$，除以 $s^3$ 后为 $3s^{-2}+7$，故 $F(s)=-3/s+7s$。式 (29.4) 中乘径向场的系数是 $-s^2 F/(2a_t)=(3s-7s^3)/(2a_t)$，光滑且在零为零。直接积分的径向密度为 $2r^{-5}+3r^{-3}-5r^{-1}+7r$，因此固定外圆后发散面积是
$$
\pi\varepsilon^{-4}+3\pi\varepsilon^{-2}-10\pi\log(1/\varepsilon)+O(1) .
$$
对数项系数虽为负，领头的正幂发散仍支配正面积。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

把第一种形式沿 $z\mapsto\mu z$ 拉回，$r^{-6}dx\wedge dy$ 的系数乘 $\mu^{-4}$。方程 $32\mu^{-4}=2$ 有正解 $\mu=2$。与此同时，$r^{-2}dx\wedge dy$ 的拉回不变，所以相同的 $\rho$ 留下；若两种正规形留数不同，任意这种伸缩都不能改掉差别。命题 29.2 还说明非径向换元也无能为力，因为面积渐近的同一对数项会保留。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

由 $1/(1+\lambda s+\nu s^2)=1-\lambda s+O(s^2)$，领头系数是 $a_0=1$，而 $\rho=-\lambda$ 与 $\nu$ 无关。只改变 $\nu$ 不改变正规形 (29.3)；两边各自用切于恒等的正规化，再将两变换复合，即得到仍切于恒等的等价。改变 $\lambda$ 则改变 $\rho$，由命题 29.2 即使任取正向坐标也不能消去。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

沿角 $\theta$ 的内半径为 $r_{\rm in}=\varepsilon/\sqrt{A^2\cos^2\theta+B^2\sin^2\theta}$。固定外圆，径向积分 $a_0r^{-3}+\rho/r$ 后，内端贡献 $a_0/(2r_{\rm in}^2)-\rho\log r_{\rm in}$。其第一部分角积分为
$$
\frac{a_0}{2\varepsilon^2}\int_0^{2\pi}
(A^2\cos^2\theta+B^2\sin^2\theta)\,d\theta
=\frac{\pi a_0(A^2+B^2)}{2\varepsilon^2}.
$$
对数部分中 $-\rho\log r_{\rm in}=\rho\log(1/\varepsilon)+(\rho/2)\log(A^2\cos^2\theta+B^2\sin^2\theta)$。第二项的角积分固定且有限，所以对数系数仍是 $2\pi\rho$。当 $A=B=1$ 时，上式的幂项退回圆形切口的 $\pi a_0/\varepsilon^2$。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**解 30.1。** $\sin\theta$ 的整圈平均为零，所以 $b=2$。角度提升为 $\Theta=\theta+(x/2)(1-\cos\theta)$，于是 $\partial_\theta\Theta=1+(x/2)\sin\theta=a/2$，且 $x\theta$ 混合微分在与 $dx$ 楔乘时消掉。故 $2x^{-m}dx\wedge d\Theta=x^{-m}(2+x\sin\theta)dx\wedge d\theta$。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**解 30.2。** $b_*=3+5x^2$，需要消掉的原函数是 $F=-2/x$，因为 $F'=2/x^2=(b-b_*)/x^3$。于是
$$
X_t=\frac{2x^2}{3+2tx+5x^2}\,\partial_x.
$$
它在零圈外对应 $-F$ 的正分子，核对为 $\iota_{X_t}\omega_t=(2/x)\,d\Theta=-F\,d\Theta$。正规形是 $(3/x^3+5/x)\,dx\wedge d\Theta$，且横向微分在 $x=0$ 为恒等。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**解 30.3。** $m=2$ 时 $x^{-2}$ 对应首项，$x^{-1}$ 已经是对数项，中间没有别的极点幂。差的原函数只有 $F(x)=\int_0^x R(s)\,ds=O(x)$。故 $X_t=-x^2F/b_t$ 至少三阶消失。没有中间幂不代表不能进一步消去光滑的面积项。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**解 30.4。** 因 $dx\wedge d\Theta=(\partial_\theta\Theta)\,dx\wedge d\theta$，若新系数为 $b(x)$，必满足 $b(x)\partial_\theta\Theta=a(x,\theta)$。把角度提升在一圈上积分，因度数为一知 $2\pi b=\int a$，所以先确定了 $b$；再积分确定 $\Theta$，只差随 $x$ 光滑变化的角度常量。取 $\Theta(x,0)=0$（模 $2\pi$）就固定了它。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**解 30.5。** 系数是 $x^m/a$，$a$ 为正，因此 $m$ 奇数时从负侧的负号变到正侧的正号，偶数时两侧都正。横向场在 $x=0$ 至少二阶消失，流固定零圈并在其附近保持两侧及法向取向；同一选择的角度也始终保向。它既不会互换两侧，也不会改变零点消失阶数，因此符号差异不变。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**解 31.1。** 分别用原函数 $-b_0/(2x^2)$ 与 $\rho\log x$，得到
$$
\mathcal A(\varepsilon)
=2\pi\left(\frac{b_0}{2}(\varepsilon^{-2}-r^{-2})+\rho\log(r/\varepsilon)\right).
$$
故首幂系数为 $\pi b_0$，对数周期为 $2\pi\rho$。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**解 31.2。** 对每个角度，以 $\varepsilon c(\theta)$ 代入下限。负二次幂的系数成为 $(b_0/2)\int_0^{2\pi}c(\theta)^{-2}\,d\theta$。对数部分为 $\rho\int_0^{2\pi}(\log(r/\varepsilon)-\log c(\theta))d\theta$，所以 $\log(1/\varepsilon)$ 的系数仍是 $2\pi\rho$。除非 $c^{-2}$ 的平均恰为一，首项系数会改变。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**解 31.3。** 令 $\phi(x,\theta)=(\frac52x,\theta)$。二阶首项的系数经拉回变为 $5(5/2)^{-1}=2$，对数项仍是 $3\,dx/x\wedge d\theta$，所以给出所求。法向微分是 $5/2$ 而非一；这正用了本章允许的横向缩放。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**解 31.4。** 虽然两者同为四阶，且首幂的差本可用法向缩放消去，但对数周期各为 $2\pi$ 和 $4\pi$。任意保持指定零圈、余定向和圆周定向的光滑变化都会给一个 $x=\varepsilon\beta(\varepsilon,\theta)$ 的新切口，按 (31.1) 的比较不会改变对数周期，故不能等价。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**解 31.5。** $m=1$ 时首项就是 $b_0\,dx/x\wedge d\theta$；$d(\lambda x)/(\lambda x)=dx/x$，任意 $\lambda>0$ 都不会改变系数。对数周期为 $\int_0^{2\pi}a(0,\theta)d\theta=2\pi b_0$；因 $a>0$，它严格为正，不能为零。

</div>


## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**解 32.1。** $\{xy,h\}=x(2y)+(-2x)y=0$。另有 $\{h^2,x\}=4hx,\ \{4xy,x\}=-4hx$，以及 $\{h^2,y\}=-4hy,\ \{4xy,y\}=4hy$，因此三括号均零。坐标括号矩阵反对称，三条不同的非对角元为 $2x,-2y,h$。它只在原点为零；其余至少有一个非零二阶子式，故复秩二。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**解 32.2。** 交换于该矩阵的变换必须各自保持它的两个特征线，故稳定子正是 $\operatorname{diag}(a,a^{-1})$，$a\in\mathbb C^\times$。该点 $h=2$，在 $x,y$ 坐标下 $\omega=\tfrac12 dx\wedge dy$（离开该点时系数随 $h$ 变化）。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**解 32.3。** $q^2=-2,\ p=-2/q$，所以原像为 $(i\sqrt2,i\sqrt2)$ 与 $(-i\sqrt2,-i\sqrt2)$。目标矩阵是 $\begin{pmatrix}1&1\\-1&-1\end{pmatrix}$，核是 $\mathbb C(1,-1)$，像也是这条线。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**解 32.4。** 计算得 $\{-qp,q^2/2\}=q^2$，$\{-qp,-p^2/2\}=p^2$，$\{q^2/2,-p^2/2\}=-qp$，分别等于 $2x,-2y,h$。在 $q\ne0$ 时，
$$
\frac{d(-qp)\wedge d(q^2/2)}{q^2}
=\frac{(-p\,dq-q\,dp)\wedge q\,dq}{q^2}=dq\wedge dp.
$$
在 $p\ne0$ 时改用 $-dh\wedge dy/(2y)$ 也给同一结果，故覆盖的无分支部分确实是局部辛同构。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**解 32.5。** $2h\,dh+4y\,dx+4x\,dy=0$。当 $x,y\ne0$，和 $dh$ 作外积即得 $dh\wedge dx/x=-dh\wedge dy/y$。当 $h\ne0$，把 $dh=-2(y\,dx+x\,dy)/h$ 分别代入前两图，均得 $dx\wedge dy/h$。锥尖的三个坐标全零，且 $dC=0$，既没有这些图的非零分母，也不能把水平面在该点视作光滑二维叶。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**解 33.1。** 由矩阵的第一列，$L=\mathbb C(1,-1)$。根据 (33.2)，$z=-1,\lambda=y=1$。由 (33.3)，$w=-1,\mu=-1$，并与该图公式给出的 $\mu=x$ 一致。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**解 33.2。** $dw=-z^{-2}dz$，所以 $\mu=-z^2\lambda$，且 $d\mu=-z^2d\lambda-2z\lambda\,dz$。因此 $dw\wedge d\mu=dz\wedge d\lambda$。零截面的法向是原纤维方向，其过渡规则就是余切线丛的规则。余切丛的亚纯截面 $dz$ 在有限图无零无极，在无穷远图有二阶极点，所以次数为 $-2$。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**解 33.3。** 对 (33.2) 求导，在 $\lambda=0$ 时，$z$ 方向的微分为零，纤维方向的非零像是 $(-2z,-z^2,1)$，所以 $d\pi$ 的复秩为一。源的 Poisson 双向量为 $\partial_z\wedge\partial_\lambda$，由于其中一个方向被杀掉，推到目标得到零，恰等于锥尖的零 Poisson 张量。映射保持括号不要求其微分在每点可逆。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**解 33.4。** 矩阵可写为 $\tfrac12(-p,q)^{\mathsf T}(q,p)$，所以 $L=\mathbb C(-p,q)$。当 $p\ne0$ 时 $z=-q/p,\lambda=y=-p^2/2$，且
$$
d(-q/p)\wedge d(-p^2/2)=(-dq/p+q\,dp/p^2)\wedge(-p\,dp)=dq\wedge dp.
$$
沿 $q=0$ 趋零时，入射线始终为 $\mathbb C(1,0)$；沿 $p=0$ 则为 $\mathbb C(0,1)$。得到不同的极限，故即便允许任取例外曲线上的一个点，也没有连续延拓。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**解 33.5。** 将 $[-2st:-t^2:s^2]$ 代入，$4s^2t^2-4s^2t^2=0$。反过来若 $y\ne0$，归一成 $y=1$ 后令 $s=1,\ t=-h/2$，关系强制 $x=-t^2$；若 $y=0$，则 $h=0$ 且 $x\ne0$，对应 $s=0,t=1$。因此像恰是该圆锥曲线。对任一非零幂零矩阵 $A_0$，$(\varepsilon A_0,\operatorname{im}A_0)$ 在 $\varepsilon\to0$ 时趋向 $(0,\operatorname{im}A_0)$，方向保存在线坐标中。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**解 34.1。** 取 $q=2e_1$，$p=(3/2)e_1+(\sqrt{11}/2)e_2$，于是 $q\cdot p=3$，$|p|^2=(9+11)/4=5$。所以 $K=4\cdot2\cdot(5/2)-9=11$，也等于这两个向量只在第一、二坐标形成的面积平方。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**解 34.2。** 取 $(q,p)=(e_1,e_2)$ 与 $(q',p')=(e_1,-e_2)$，Gram 矩阵都为单位矩阵。若平面旋转固定第一矢量 $e_1$，它就是恒等，不能反转第二矢量。要记录有向面积 $\det(q,p)$ 的符号；在满秩情形，Gram 已给定其绝对值。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**解 34.3。** 各梯度依次为 $(q,0),(p,q),(0,p)$。代入典范式得 $\{a,b\}=|q|^2=2a$、$\{b,c\}=|p|^2=2c$、$\{a,c\}=q\cdot p=b$。于是 $\{-b,a\}=2a$、$\{-b,-c\}=2c=-2f$、$\{a,-c\}=-b=h$。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**解 34.4。** 有 $\{K,a\}=4a(-b)-2b(-2a)=0$，$\{K,b\}=4(2ac-2ac)=0$，$\{K,c\}=4bc-2b(2c)=0$。若 $K>0$，$a=0$ 将逼 $b=0$ 且 $K=0$，故 $a>0$。给任意 $a>0,b\in\mathbb R$，取 $c=(\ell^2+b^2)/(4a)>0$ 即得唯一点，参数化和逆投影均光滑。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**解 34.5。** 此时 $b=0$。按 $(a,b,c)$ 的顺序，矩阵的非零项只有 $(2,3)$ 元 $2c$ 和 $(3,2)$ 元 $-2c$，秩为二；$dK=4c\,da$。水平面的切平面由 $db,dc$ 对应的方向张成，正是括号的像。退化的只是用 $|q|$ 除量的径向坐标，而不是辛叶。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**解 35.1。** $a=2,b=-2,c=\tfrac12(1+9/4)=13/8$，故 $4ac-b^2=13-4=9$。取 $U=0$ 时 $\dot r=k=-1$，$\dot k=\ell^2/r^3=9/8$。虽然原自由轨道是直线，半径的二阶导数并不必为零。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**解 35.2。** 因 $\ell=0$，有 $c=k^2/2$，所以 $v=|k|$，$w=-rk/|k|$。在 $k>0$ 的分支，$(v,w)=(k,-r)$，括号为 $\{k,-r\}=1$；在 $k<0$ 处，$(v,w)=(-k,r)$，括号同为一。$k=0$ 不在 $v>0$ 的这一张图内。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**解 35.3。** 自由流使 $s(t)=1-2t$、$\xi(t)=-2$，在 $t=1/2$ 到中心。此刻 $(a,b,c)=(0,0,2)$，不在锥尖。其半径 $r=|1-2t|$ 在经过时呈 V 形，但连续的 $s(t)$ 和 Gram 三元组都光滑。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**解 35.4。** 有效势 $W(r)=\omega^2r^2/2+\ell^2/(2r^2)$，$W'(r)=\omega^2r-\ell^2/r^3$。驻点 $r_0^2=\ell/\omega$ 是唯一的，$W(r_0)=\omega\ell$，且 $W''(r_0)=\omega^2+3\ell^2/r_0^4=4\omega^2$。因此线性化小振动频率为 $2\omega$，与 (35.3) 给出的频率相同；在正的平衡半径附近，$a=r^2/2$ 与 $r$ 是光滑等价的坐标。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**解 35.5。** 有效势导数为 $4\gamma r^3-\ell^2/r^3$，故唯一驻点 $r_0=(\ell^2/(4\gamma))^{1/6}$。二阶导数为 $12\gamma r^2+3\ell^2/r^4$，对所有 $r>0$ 严格正；在驻点还可用 $\ell^2=4\gamma r_0^6$ 化为 $24\gamma r_0^2$。该点为严格极小，对小的径向扰动存在恢复式二阶势。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**解 36.1。** 初始 Gram 矩阵为 $\operatorname{diag}(1,4)$，双向量 $2e_1\wedge e_2$。$T$ 行列式为一，故 $q'=2e_1+2e_2$、$p'=e_1+2e_2$，得到

$$
g(Q')=\begin{pmatrix}8&6\\6&5\end{pmatrix},\qquad
L(Q')=(4-2)e_1\wedge e_2=2e_1\wedge e_2.
$$

新 Gram 矩阵的行列式仍为四但矩阵本身改变，说明右变换只保持后一商的完整数据，而保持前一商的 Casimir。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**解 36.2。** 把 $L_{ij}=q_i p_j-q_jp_i$ 代入典范括号，先对 $q$ 求导再与另一函数的 $p$ 导数点乘，并减去反过来的项。第一对的结果是 $p_1q_3-q_1p_3=-L_{13}$；第二对为 $-p_2 q_3+q_2p_3=L_{23}$；第三对的两份内积分别为 $-p_1q_2$ 与 $-q_1p_2$，相减为 $q_1p_2-q_2p_1=L_{12}$。因此三个结果分别为 $-L_{13},L_{23},L_{12}$。而 $\{a,L_{12}\}=q\cdot(\partial_p L_{12})=-q_1q_2+q_2q_1=0$。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**解 36.3。** 写 $\delta q=\alpha e_1+\lambda e_2+x$、$\delta p=\mu e_1+\beta e_2+y$，$x,y\perp\operatorname{span}(e_1,e_2)$。Gram 的变化为对角 $2\alpha,2\beta$ 与非对角 $\lambda+\mu$，故 $\ker dg$ 由 $\alpha=\beta=0,\lambda+\mu=0$ 描述，$x,y$ 任意。双向量变化为 $(\alpha+\beta)e_1\wedge e_2+x\wedge e_2+e_1\wedge y$，故 $\ker dL$ 由 $\alpha+\beta=0,x=y=0$ 描述，$\lambda,\mu$ 任意。交集剩 $\alpha=\beta=0,x=y=0,\mu=-\lambda$，即单个平面内旋转方向。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**解 36.4。** $U$ 为八维开集；Gram 目标是三维正定锥，简单双向量目标的维数 $2n-3=5$，固定非零长度辛叶的维数四。Gram 的正 Casimir 叶只有二维，而四维有向二平面叶为四维光滑流形；由局部同调（或流形维数不变性），它们不能同胚。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**解 36.5。** 两者双向量都为零。右作用只在原两列的线性张成空间内重新组合，因此第一对的任何右轨道点的列空间都为 $\mathbb R e_1$；第二对的列空间为 $\mathbb R e_2$，没有同一右轨道。秩一处不能再把固定 $L=0$ 的整个纤维认作单个自由轨道，且秩、切空间维数均与正则开集不同，不能直接套用 (36.2)。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

**解 37.1。** $\alpha=2,\beta=1/2$，$\ell=\sqrt{8-1}=\sqrt7$，$\gamma=\sqrt7/2$。定 Gram 水平的标架表达中，限制辛形式仅依赖 $\alpha\gamma=\ell$；因此不同正定 Gram 矩阵但相同的 $\ell$，经标架识别并取同一个有向平面商后均给 $\Omega_\ell$，而不必具有相同的原始 $q,p$。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

**解 37.2。** 两变化都水平。第一组代入 (37.2) 得 $\ell(e_3\cdot e_3)=\ell$。对应复水平切向量分别为 $e_3/\sqrt2,ie_3/\sqrt2$，Hermite 内积是 $i/2$，Fubini–Study 形式的值 $2\operatorname{Im}(i/2)=1$，乘 $\ell$ 得同一结果。若第二变化为 $ie_4/\sqrt2$，两轴内积为零，两形式都给零。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

**解 37.3。** 设 $H=G^{1/2}$ 为正定平方根。$T^{\mathsf T}GT=G$ 等价于 $(HTH^{-1})^{\mathsf T}(HTH^{-1})=I_2$。共轭不变行列式，所以同时要求 $\det T=1$ 正好使 $HTH^{-1}\in SO(2)$。反向构造 $T=H^{-1}RH$ 对任意 $R\in SO(2)$ 都满足两个条件。若 $G$ 退化，$H$ 不可逆，不能作此共轭；在秩一 Gram 水平上的轨道及稳定子可能非紧，不能直接应用该圆周约化。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

**解 37.4。** $n=4$ 时复维 $d=2$，辛体积为 $2(6\pi)^2/2!=36\pi^2$；$n=5$ 时复维 $d=3$，辛体积为 $2(6\pi)^3/3!=72\pi^3$。按 (37.3)，缩放角动量长度使辛形式乘长度比例，故辛体积按 $\ell^d$ 缩放。Euclidean 度量诱导的 $2d$ 维体积在 $\Lambda^2$ 中缩放双向量时却按 $\ell^{2d}$ 缩放，所以两种量不是同一几何定义。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

**解 37.5。** 在固定三维子空间中，用其定向叉乘把有向二平面识别为单位法向的二球面。其切向变化仍是 (37.2) 中 $x=sN,y=tN$ 的二维部分，限制形式为 $\ell$ 倍球面积且处处非退化，故这是辛嵌入的二球面，辛面积 $4\pi\ell$。将该三维空间复化得 $\mathbb{CP}^2$ 线性子空间，其中二次曲面的限制为光滑二次曲线（圆锥曲线）；其直线交数为二，Fubini–Study 面积为 $4\pi$，乘 $\ell$ 得同一值。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

**解 38.1。** 对 $d_0 f=(zf_y,-zf_x,0)$，有 $z[(zf_y)_x+(-zf_x)_y]=z^2(f_{yx}-f_{xy})=0$，另外两项也零，所以 $d_1d_0=0$。对 $d_1(a,b,c)$ 的后两项，$d_2$ 给 $z[(zc_y)_x+(-zc_x)_y]=0$，故 $d_2d_1=0$。最后 $d_0 f=0$ 恰要求 $zf_x=zf_y=0$，多项式整环中 $z$ 不是零因子，遂 $f$ 只依赖 $z$，零阶上同调就是 $\mathbb R[z]$。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

**解 38.2。** 对 $(x,0,z)$，第一分量的微分 $z(1+0)-z=0$，后两项亦零，所以为余循环。其读数 $\gamma=c/z=1$，而每个 $d_0 f$ 的第三分量恒为零，因此此类非零。对 $(z,0,0)$，散度和第三分量全零，所以也是余循环；但它等于 $d_0 y=(z,0,0)$，故是余边界，上同调类为零。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

**解 38.3。** $d_2$ 不依赖第一项，故 $(x^2,0,0)$ 是余循环。原势 $F=0$，减去 $d_1(0,0,-x^2)$ 后得到 $(0,0,-2xz)$，其规范势为 $\widetilde F=zx^2$。在 (38.3) 中第一层 $A=0$、第二层 $B=x^2$ 非常数读数非零，故不能作为二次余边界消去。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

**解 38.4。** $q_x+r_y=0+0=0$，确是余循环。可取 $F=z^2(y+x^2)$，因为 $F_y=z^2$、$-F_x=-2z^2x$。此势全含 $z^2$，由 (38.3) 类为零。显式地取 $a=xy+x^3/3,b=0,c=z(y+x^2)$，则 $c=z(a_x+b_y)$，代入 $d_1$ 得 $(0,z^2,-2z^2x)$，也直接给出余边界。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

**解 38.5。** 齐次二次多项式空间维数 $\binom42=6$，四个链群维数依次为 $6,18,18,6$。(38.5) 给四个上同调维数 $1,5,7,3$。$d_0$ 的核维数为一，所以秩为五；$d_1$ 的核维数为 $5+5=10$，秩八；$d_2$ 的像维数为 $6-3=3$，秩三，因而二次核维数十五、减去 $d_1$ 的八维像后为七，全部一致。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

**解 39.1。** $\{x,R\}=P R_y+Q R_z$，$\{y,-Q\}=P Q_x-R Q_z$，$\{z,P\}=-Q P_x-R P_y$。三项相加就是 (39.1)。任意由光滑双向量诱导的双导子，其 Jacobiator 为交错三导子，所以在三个坐标生成的切空间上，由唯一的三坐标组 $(x,y,z)$ 的值确定整个 Jacobiator；该值为零即全部 Jacobi 恒等式成立。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

**解 39.2。** $F=x^3/3+zy^2/2$，故 $q=zy$、$r=-x^2$、$p=0$，满足 $q_x+r_y=0$。由 (39.2)，二阶障碍为 $A_x B_y-A_y B_x=x^2 y$。这是不含 $z$ 的非零多项式，而二阶补项的线性 Jacobiator 总为 $z(q_{2,x}+r_{2,y})$，不可能与它相消。因此不存在该规范一阶代表的形式多项式延拓，甚至二阶方程就无解。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

**解 39.3。** $A=x^3/3$、$B=x^2/2$ 都不是常数，所以作为 (38.3) 的两个独立读数均非零。它们只依赖 $x$，Jacobian 为零。$F_y=0,F_x=x^2+zx$，故精确括号为 $\{x,y\}=z,\{x,z\}=0,\{y,z\}=-\varepsilon(x^2+zx)$，其余由反对称和导子规则确定。由 (39.1) 或 (39.2) 直接得 Jacobiator 为零，无须添加任何高阶补项。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

**解 39.4。** 有 $A_y=y^3,A_x=x^3$，故 $\pi_\varepsilon=z\partial_x\wedge\partial_y+\varepsilon y^3\partial_x\wedge\partial_z-\varepsilon x^3\partial_y\wedge\partial_z$。一个 Casimir 为 $C=z^2/2-\varepsilon(x^4+y^4)/4$；其梯度为 $(-\varepsilon x^3,-\varepsilon y^3,z)$，直接代入括号可验证。非零实 $\varepsilon$ 时秩零集合恰由 $z=x^3=y^3=0$ 给出，只有原点；原线性括号的秩零集合为整张平面。任何局部 Poisson 微分同胚必须保持秩零集合，不可能把附近一个单点变成平面开片，故不能局部线性化。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

**解 39.5。** 按第 20 章的坐标改动公式，形式参数变换 $x_i'=x_i-\varepsilon D_i(x)$ 将首阶改变量减去 $d_1D$，还原为 $\beta$。它对 $\varepsilon=0$ 为恒等，故存在逐阶形式逆，且换坐标保持 Jacobi 恒等式。若存在以 $\beta'$ 为首阶的形式多项式 Poisson 家族，改坐标后就得到以规范代表 $\beta$ 为首阶的家族。若其二阶障碍 $A_xB_y-A_yB_x$ 为非零，式 (39.3) 告诉我们后一家族不可能存在，矛盾。所以换同类首阶代表无法躲过该障碍。

</div>

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

**解 40.1。** $s=|x|^2$ 在旋转下不变，而 $g\cdot\ell_a=\ell_{ga}$，故 $c(ga)=s^j\ell_{ga}=g\cdot c(a)$，确为等变。由 (40.3)，$(dc)(a,b)=c(a\times b)=s^j\ell_{a\times b}$。取 $a=e_1,b=e_2$ 得 $s^j x_3$，非零多项式，故 $c$ 不为余循环。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

**解 40.2。** 若 $f(s)\nu=db$，由于 $f(s)\nu$ 不变，旋转平均给 $f(s)\nu=\mathcal Pdb=d\mathcal P b$。但 $\mathcal P b$ 是不变二次余链，而不变复形的 $d_2=0$（因为其 $d_1$ 已满射且 $d^2=0$），于是 $f(s)\nu=0$，即 $f$ 在半线上恒零（多项式情形即零多项式）。全复形中的 $d_2$ 可以非零，但其像和不变余链的交仅为零，这正是平均投影保持微分所保证的。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

**解 40.3。** 由 (40.5)，$m=0,2$ 时零阶和三阶各秩一，中间阶为零；$m=1,3$ 四阶全部秩零。两种情形上同调交错和都为零。齐次系数空间的维数为 $d_m=\binom{m+2}2$，原余链四阶的秩为 $d_m,3d_m,3d_m,d_m$，交错和也是 $d_m(1-3+3-1)=0$，核对一致。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

**解 40.4。** $g\cdot c(g^{-1}a)=\ell_{gB^{\mathsf T}g^{-1}a}$，所以平均对应矩阵是各旋转共轭 $B^{\mathsf T}$ 的积分。该矩阵与所有旋转交换；因任一轴的稳定子群只共同固定该轴，一个交换矩阵必保持每个一维方向，进而为标量恒等矩阵。迹在共轭下不变，求迹确定该标量为 $\operatorname{tr}B/3$。所以平均确为题目中的余链。若 $B=I$，平均保留原余链 $c(a)=\ell_a$ 而非零；它却不是余循环，因而这并不与 $H^1_\pi=0$ 矛盾。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

**解 40.5。** $F(s)=e^{-s}$，是闭半线上的光滑非零函数。三次多向量必为余循环（最高次数三），此处系数旋转不变，由 (40.4) 得 $F(s)\nu$ 上同调非零。若 $F(s)=s^2=(x_1^2+x_2^2+x_3^2)^2$，系数齐次次数四，而多向量次数三即上同调次数三。两种分次必须分开，不能把系数次数四误作四阶 Poisson 上同调。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

**解 41.1。** 稳定 $x\ne0$ 的轴旋转迫使 $B(x)$ 平行于 $x$。在第一轴上 $B(re_1)=\varphi(r)e_1$，旋转将 $r$ 变为 $-r$ 说明 $\varphi$ 为奇多项式，故 $\varphi=r f(r^2)$，其中 $f$ 是多项式。通过旋转推广到任意 $x\ne0$，并由多项式连续性推广至零点，得到 $B(x)=f(s)x$。其对应括号为 $f(s)\pi_0$，因为 $s$ 在线性括号下为 Casimir，Jacobiator 只是原 Jacobiator 乘 $f^2$，故恒为零。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

**解 41.2。** 到标准线性括号的坐标是 $y=x/(2+s)$，原点导数 $I/2$；到自身线性部分 $2\pi_0$ 的坐标为 $z=2x/(2+s)$，原点导数 $I$。二者均因 $s$ 为 Casimir 有 $\{y_i,y_j\}=\sum\epsilon_{ijk}y_k$、$\{z_i,z_j\}=2\sum\epsilon_{ijk}z_k$，验证目标一致。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

**解 41.3。** $f(r^2)=r^2$，正叶面积为 $4\pi/r$，所以 $\rho(r)=1/r$ 是从 $(0,\infty)$ 到自身的光滑递减微分同胚。径向公式给 $T(x)=x/|x|^2$，它是到标准线性非零空间的 Poisson 同构，而 $|T(x)|=1/|x|$ 在 $x\to0$ 时趋无穷，不可能以有限点连续延拓。实际上 $\pi_f$ 在原点的一次项为零，标准 $\pi_0$ 的一次项非零；若要求通过原点的局部 Poisson 微分同胚，它也必须保持零点的线性近似，因此不可能存在其他这样的延拓。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

**解 41.4。** 辛面积匹配为 $r/3=\rho(r)/2$，所以 $\rho(r)=2r/3$。$f<0,\widetilde f>0$，需要 $\sigma=-1$，给 $y=-2x/3$。原括号 $\{x_i,x_j\}=-3\sum\epsilon_{ijk}x_k$，因此 $\{y_i,y_j\}=(-2/3)^2(-3)\sum\epsilon_{ijk}x_k=2\sum\epsilon_{ijk}y_k$，正是目标括号。若不取负号，则目标系数变为负二，未达到指定同构。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

**解 41.5。** $A_f(r)=r/(1+r^4)$，导数 $(1-3r^4)/(1+r^4)^2$。唯一临界半径 $r_*=3^{-1/4}$，此处极大值 $r_* /(1+1/3)=3^{3/4}/4$。两个最大正半径单调开区间为 $(0,r_*)$ 和 $(r_*,\infty)$，在二者上 $A_f$ 都是到 $(0,3^{3/4}/4)$ 的区间微分同胚，径向变换可取 $T(x)=x/(1+|x|^4)$。在临界半径处 $A_f'$ 为零，不可能继续作为光滑区间微分同胚跨过去；由必要条件 (41.6)，任何 Poisson 同构到线性环带的诱导半径映射都必须等于 $A_f$，所以不仅是本构造失败，还排除了任意其他形状的同构。

</div>

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

**解 42.1。** 由定理 42.1，全部同叶点为 $(t,2e^{2s},e^{3s})$，其中 $t,s\in\mathbb R$。若第一平面坐标为 $16$，需 $e^{2s}=8$，继而 $e^{3s}=8^{3/2}=16\sqrt2\ne8$，故 $(0,16,8)$ 不同叶。若第一平面坐标为 $8$，需 $e^{2s}=4$，恰有 $e^{3s}=8$，故 $(5,8,8)$ 同叶。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

**解 42.2。** 周期 $T=2\pi/2=\pi$，辛面积按其辛定向为 $5T=5\pi$，与半径无关。角坐标下 $d\theta=-2ds$，因此 $\omega=-\tfrac12dt\wedge d\theta$；若按 $dt\wedge d\theta$ 的坐标定向积分是负值，不是正辛面积。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

**解 42.3。** 由 (42.4)，标签角度 $\theta-(3/2)\log|u|=1-6=-5$，取模得到 $2\pi-5$。每条非零轨道的半径为 $e^{2s}|u|$，严格单调，故参数不能出现非零周期。叶由 $\mathbb R_t\times\mathbb R_s$ 参数化，是单连通的平面，不与圆柱同胚。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

**解 42.4。** 取 $p_n=(0,1,-n^{-3})$ 和 $q_n=(0,n^{-2},-1)$。线性流参数 $s=-\log n$ 将前者送后者；分别趋于 $(0,1,0)$ 和 $(0,0,-1)$。两个目标点属于不同的不相交正则轨道，而任意含目标叶的饱和开邻域都会含充分大 $n$ 的相应点，因此因同叶而必相交。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

**解 42.5。** 由 $\omega=-dt\wedge dx/2$，正辛面积为 $(3)(5-1)/2=6$。若两个不同的零秩点为 $(t_1,x_1,0)$、$(t_2,x_2,0)$，则 $(t_1,x_1,1/n)$ 与 $(t_2,x_2,1/n)$ 同在一张 $y=1/n$ 正则叶上，分别趋于给定点。两个极限本身都是零维叶；这个序列说明整空间的叶商同样不能分离它们。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

**解 43.1。** 权重 $6i-4j=0$ 等价于 $3i=2j$，故 $i=2k,j=3k$。环为 $\mathbb R[x^2y^3]$；总次数为 $5k$，至多十的单项式基为 $1,x^2y^3,x^4y^6$。不存在 $t$ 次数为正的额外多项式，因为 (43.1) 在稠密正则区成立。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

**解 43.2。** 该括号的正则区为 $y\ne0$。在这里 (43.1) 给 $\partial_t F=0$ 及 $-3y\partial_yF=0$，故两偏导均为零。稠密性和光滑性将其推广至整个空间，因此 $F=\varphi(x)$，$\varphi$ 是任意一元光滑函数；反之如此函数显然满足 Casimir 方程。在 $y=0$ 平面单独任意改动会破坏连续性，没有额外的 $t$ 依赖函数。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

**解 43.3。** $V=(x+y)\partial_x+y\partial_y$。在指定基上依次作用为 $2x^2+2xy,\,2xy+y^2,\,2y^2$，故列向量矩阵为

$$
\begin{pmatrix}2&0&0\\2&2&0\\0&1&2\end{pmatrix}.
$$

行列式为 $8$，核为零。对任意 $(x,y)$，指数流 $e^s(x+sy,y)$ 在 $s\to-\infty$ 时趋于原点；连续 Casimir 在非零平面轨道上取常数，故值等于其在原点的连续极限。它在正则区与 $t$ 无关，由连续性延至秩零集，因而全局为常数。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

**解 43.4。** 正象限中令 $c=x^{\sqrt3}y$。取 $\varphi(c)=\exp[-1/((c-1)(2-c))]$ 当 $1<c<2$，其他 $c$ 上为零；这是光滑函数，因为指数衰减使全部导数在两个端点都趋零（每阶导数为指数因子乘有理函数，指数衰减压过任意固定阶极点）。令 $F=\varphi(c)$ 于正象限，其他区域为零。由命题 43.2 的局部恒零论证，$F$ 全局光滑且是 Casimir；例如 $x=1,y=3/2$ 时非零。由于 $\sqrt3$ 无理，命题 43.1 说明多项式 Casimir 只能为常数，故该非恒定函数不是多项式。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

**解 43.5。** 多项式环为 $\mathbb R[xy]$，两点的 $xy$ 都等于一。正象限上定义 $F(x,y)=\varphi(xy)$，其他区域为零，其中 $\varphi$ 是支撑于 $(1/2,3/2)$ 内且 $\varphi(1)=1$ 的光滑截断函数；于是 $F$ 在两点分别取一和零，光滑性与不变性同 (43.6)。对正 $x$ 轴、负 $y$ 轴，从 $(0,1,-1/n)$ 取 $s=-\log n$ 到 $(0,1/n,-1)$，两点同叶且分别收敛到两条目标叶。任何连续 Casimir 在序列两端点相等，极限也必须相等。这一限制甚至在只定义于正则区时成立。

</div>

## 第四十四章

[回到本章习题](44_three_dimensional_jacobi_frobenius_and_invariant_densities.md#习题)

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

$\nabla\times B=(0,0,1)$，所以 $B\cdot\nabla\times B=1$。按定理 44.1 的坐标计算，Jacobiator 等于它的负数 $-1$，与第1章直接用三个坐标括号计算一致。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

$B=\nabla(x_3^2/2)$，旋度为零，因此 Jacobi 成立且 $\rho=1$ 满足 (44.2)。在 $x_3\ne0$ 处，切平面是水平平面，正则叶为 $x_3=c\ne0$ 的整张平面；在 $x_3=0$ 上 $B=0$，每一点各自是零维叶。这个例子里虽有零秩面，却没有共同体积的障碍。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

$\rho\alpha=\rho e^{x_1}\,dx_3$。闭性要求 $\partial_1(\rho e^{x_1})=\partial_2(\rho e^{x_1})=0$，所以全部答案是 $\rho=e^{-x_1}a(x_3)$，其中 $a$ 为光滑正函数。因 $B$ 与 $\nabla x_3$ 平行，$x_3$ 是非恒定 Casimir。它也直接给出水平叶的标签。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

在第一种环面上，$\cos(2\pi(x_1+2x_2))$ 是光滑周期函数，梯度与 $(1,2,0)$ 平行，故为 Casimir。第二种候选实线性坐标 $x_1+\sqrt2 x_2$ 不能作为周期实函数下降到环面。更一般地，若有周期 Casimir，则 $B\times\nabla C=0$ 导出 $(B\times k)\widehat C(k)=0$；没有非零整数频率平行于 $(1,\sqrt2,0)$，所以只剩零频，所有周期 Casimir 都是常数。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

$\nabla\times B=(0,-2x_1,0)$，与 $B$ 正交，所以 Jacobi 成立；它在 $x_1=0$ 处为零，而均匀体积的模向量正由这个旋度给出。若存在正的 $\rho$，则闭性要求 $\partial_1(\rho x_1^2)=\partial_2(\rho x_1^2)=0$。对任意固定 $x_3$，此乘积必须在整个 $x_1,x_2$ 横截面上为常数，且由 $x_1=0$ 处的值可知常数为零。到 $x_1\ne0$ 就与 $\rho>0$ 矛盾。

</div>

## 第四十五章

[回到本章习题](45_two_invariant_poisson_pencils_and_time_reparametrization.md#习题)

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

此处 $V=e_3$，相容性正好是 $\partial_3\tau=0$。$e^{x_1}+e^{x_2}$ 满足，$e^{x_3}$ 不满足。后一种的和向量为 $B=(1,e^{x_3},0)$，旋度为 $(-e^{x_3},0,0)$，点积 $-e^{x_3}\ne0$，直接说明混合括号不满足 Jacobi。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

新场是 $(1+|M|^2)(M\times\nabla H)$，依旧与 $\nabla C,\nabla H$ 正交，故守恒量不变。共同保的正密度可取 $(1+|M|^2)^{-1}$，相对于角动量空间的 Lebesgue 体积。在半径 $r$ 的球面上因子恒为 $1+r^2$，故新周期为旧周期的 $1/(1+r^2)$ 倍。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

$V_1=M_2(M_3/I_3)-M_3(M_2/I_2)=M_2M_3(I_3^{-1}-I_2^{-1})$。在 $B_1=\nabla H$ 时，$X_C^{(B_1)}=\nabla H\times\nabla C=-V$，而 $X_{-C}^{(B_1)}=V$。所以不补负号，会把同一条轨道的方向反过来。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

$V=(x_2,-x_1,0)$，在单位圆上速度模为一，$\lambda=2+\cos\theta$，故 $T_\lambda=\int_0^{2\pi}(2+\cos\theta)^{-1}\,d\theta$。在 $\theta=\pi$ 处分两段取 $t=\tan(\theta/2)$，两段合起来得到
$$
                     \int_{\mathbb R}\frac{2\,dt}{3+t^2}
                            =\frac{2\pi}{\sqrt3}.
$$
同样的一段弧长，所需时间随 $1/\lambda$ 增加。用 $\lambda$ 的均值二去除原周期会给 $\pi$，不是正确结果。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

令 $g=\rho\lambda$。用 (44.2) 的旋度条件，$\nabla\times(g\nabla C)=\nabla g\times\nabla C=0$，并且 $\nabla g\times\nabla H=0$。由于 $\nabla C$ 与 $\nabla H$ 处处线性独立，只有 $\nabla g=0$ 能同时满足两式。在连通开集内 $g$ 是正的常数，得所求；反过来任意正的常数给出梯度形式，确实共同不变。

</div>
