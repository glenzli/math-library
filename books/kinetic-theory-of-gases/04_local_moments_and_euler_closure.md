# 第四章　分子的速度分布怎样变成流体方程

在气体中划出一个小盒子，盒内的分子可以碰撞，也可以飞出盒子。碰撞并不改变分子对的总动量，但盒内的动量仍可能减少，因为有分子把它带走了。上一章已经算完碰撞中的守恒量；现在把空间输运加回来，分别记下密度、动量和能量是由什么通量带走的。三个等式最后会出现两个尚不知道的量，正好说明为什么只知道密度、平均速度和平均能量，还写不完流体方程。

## 4.1 碰撞不改变局部总量，飞行会改变

设 $d\ge2$，$x$ 是 $d$ 维空间的位置（可取整空间或周期空间），$v\in\mathbb R^d$ 是速度。令 $f(t,x,v)\ge0$ 为速度相空间密度，采用单分子质量为 $1$ 的单位；在固定 $(t,x)$ 处 $\int f\,dv$ 是质量密度，不要求它为 $1$。无外力的动力学方程写作
$$
\partial_t f+v\cdot\nabla_x f=Q(f)(t,x,v).
\tag{4.1}
$$
碰撞在同一 $(t,x)$ 处计算。这里假定 $Q$ 满足第三章命题 3.3 的速度守恒条件，即 $\int Q\,dv=0$、$\int vQ\,dv=0$、$\int |v|^2Q\,dv=0$。可取第三章的有界碰撞核作为例子。为专注于矩恒等式，假设解足够光滑，且 $f$ 及其一阶 $t,x$ 导数乘 $1+|v|^3$ 后，在速度上有局部一致的可积控制；$Q$ 的所需矩均绝对可积。这些是以下换序的假设，不是方程的适定性结论。

在 $\rho=\int f\,dv>0$ 处，定义
$$
\rho u=\int v f\,dv,\qquad
E=\frac12\int |v|^2 f\,dv,\qquad c=v-u,\qquad
\theta=\frac1{d\rho}\int |c|^2 f\,dv .
$$
$\theta$ 是中心平方速率的每维平均，对应第二章的 $\sigma^2$；它采用速度方差的单位，不直接等于以开尔文表示的温度。由于 $\int c f\,dv=0$，有 $E=\rho |u|^2/2+(d/2)\rho\theta$。

**命题 4.1（局域三条守恒律）。** 定义中心二阶矩张量和中心三阶热流向量
$$
\Pi=\int c\otimes c\,f\,dv,\qquad q=\frac12\int |c|^2c\,f\,dv.
$$
矩阵散度按行取，即 $(\nabla_x\cdot A)_i=\sum_j\partial_{x_j}A_{ij}$。那么
$$
\begin{aligned}
\partial_t\rho+\nabla_x\cdot(\rho u)&=0,\\
\partial_t(\rho u)+\nabla_x\cdot(\rho u\otimes u+\Pi)&=0,\\
\partial_t E+\nabla_x\cdot(Eu+\Pi u+q)&=0.
\end{aligned}
\tag{4.2}
$$

**证明。** 用 $1,v,|v|^2/2$ 乘式（4.1）再在速度上积分。碰撞一项分别为零；把空间导数拉到积分号外，得到三种通量 $\int v f$、$\int v\otimes v f$、$\int \tfrac12|v|^2v f$。用 $v=u+c$ 展开，中间的二阶通量因 $\int cf=0$，恰是 $\rho u\otimes u+\Pi$。能量通量中，与 $u$ 平行的项是 $Eu$，来自 $c(u\cdot c)$ 的项为 $\Pi u$，剩下的三阶中心项是 $q$。这给出式（4.2）。

全空间内若对空间边界有足够的衰减，或在周期空间内，积分散度为零，才得到全局总量不变。在一个有流体经过边界的小盒子里，散度项表示真实的流入或流出。$\Pi$ 的迹等于 $d\rho\theta$，但迹不能确定各方向的通量；同样，$q$ 需要三阶矩，不能从总平动能直接读出。

**例题 4.2（同能量、不同方向压强）。** 在三维比较平均速度为零、质量密度同为 $\rho$ 的两个 Gaussian：协方差分别为 $\operatorname{diag}(4,1,1)$ 和 $2I$。两者的 $E$ 都是 $3\rho$，可是 $\Pi$ 分别为 $\rho\operatorname{diag}(4,1,1)$ 和 $2\rho I$。第一种状态沿第一坐标方向输送的法向动量比第二种大一倍。这不违反第三章的守恒律；守恒的是总能量，并不是三个方向各自的平方速率。

## 4.2 局域 Maxwell 近似把通量闭合

由局域密度、速度和温度参数构造匹配的 Maxwell 密度
$$
\mathcal M[f](t,x,v)
=\frac{\rho}{(2\pi\theta)^{d/2}}
 \exp\!\left(-\frac{|v-u|^2}{2\theta}\right),\qquad \rho,\theta>0.
\tag{4.3}
$$
这个密度与 $f$ 的质量、动量和总能量矩都相同，但它的中心分布各向同性，中心协方差是 $\theta I$，且关于 $c$ 的奇次矩为零。因此对于它，$\Pi=pI,\ q=0$，其中 $p=\rho\theta$。把这两项作为流体闭合代入式（4.2），得到无黏可压缩 Euler 方程
$$
\partial_t\rho+\nabla_x\cdot(\rho u)=0,\quad
\partial_t(\rho u)+\nabla_x\cdot(\rho u\otimes u)+\nabla_x p=0,\quad
\partial_t E+\nabla_x\cdot((E+p)u)=0,
\qquad E=\tfrac12\rho|u|^2+\tfrac d2p.
\tag{4.4}
$$
这里的「闭合」是用少数局部参数去近似一般速度分布，从而能从 $\rho,u,E$ 算出所需通量。它不等于断言任意时空变化的 Maxwell 密度都是原动力学方程的解。事实上，对第三章的碰撞算子，局域 Maxwell 的碰撞项为零，但其输运项一般不为零。若要证明一个流体极限，必须另外说明尺度、解的紧性以及为什么通量在极限中能够取这种形式；可比较 [Bardos、Golse 与 Levermore 的原论文](https://www.cmls.polytechnique.fr/perso/golse.francois/Articles/BardosFGLevermore1991.pdf) 对正式极限推导的讨论。

**命题 4.3（光滑 Euler 运动中的压力方程）。** 设式（4.4）的解光滑且 $\rho,p>0$，记物质导数 $D_t=\partial_t+u\cdot\nabla_x$、$\gamma=1+2/d$。则
$$
D_t p+\gamma p\,\nabla_x\cdot u=0.
\tag{4.5}
$$

**证明。** 用质量方程整理动量方程得 $\rho D_t u=-\nabla_x p$。与 $u$ 点乘并再用质量守恒，得到动能密度 $E_{\mathrm{kin}}=\rho|u|^2/2$ 满足
$$
\partial_t E_{\mathrm{kin}}+\nabla_x\cdot(uE_{\mathrm{kin}})
=-u\cdot\nabla_x p.
$$
从总能量律减去该式，并展开 $\nabla_x\cdot(pu)$，得到内能密度 $e=E-E_{\mathrm{kin}}$ 满足 $\partial_t e+\nabla_x\cdot(e u)=-p\,\nabla_x\cdot u$。代入 $e=dp/2$ 即得到式（4.5）。系数 $\gamma$ 来自平动内能与压强的比例，不是从原方程中预先指定的。

## 4.3 小振幅声学是闭合后的又一次近似

在空间常量平衡 $(\rho_*,0,p_*)$ 附近，记 $\rho=\rho_*+\delta r,\ u=\delta w,\ p=p_*+\delta\pi$，其中 $\rho_*,p_*>0$、$\delta$ 是小振幅参数。把式（4.4）与式（4.5）中关于 $\delta$ 的一次项写出：
$$
r_t+\rho_*\nabla_x\cdot w=0,\qquad
\rho_* w_t+\nabla_x\pi=0,\qquad
\pi_t+\gamma p_*\nabla_x\cdot w=0.
$$
对最后一式求时间导数，再对动量式取散度：
$$
\pi_{tt}-c_s^2\Delta_x\pi=0,\qquad
c_s=\sqrt{\gamma p_*/\rho_*}.
$$
所以声学压力扰动中出现波速 $c_s$。同时 $\partial_t(\pi-c_s^2r)=0$，故一个初始的密度扰动不一定全在压力波上：密度中也可有一部分在这套线性方程里静止不动。这里先做 Maxwell 闭合、再做小振幅线性化；两步的误差不是同一件事。下一章给出一种可显式求解的碰撞替代模型，用它理解何谓「快回复到匹配 Maxwell」。

## 习题

[查看本章题解](SOLUTIONS.md#第四章)

<div data-mb-exercise="ch04-ex01">

**练习 4.1（把共同漂移和方向应力拆开）。** 在三维，速度分布是密度为 $\rho$、均值为 $(1,2,0)$、中心协方差为 $\operatorname{diag}(4,1,1)$ 的 Gaussian。求总能量密度、动量通量矩阵和能量通量向量。

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2（知道压强张量也不够）。** 取质量密度 $1$，令第一速度坐标为以概率 $1/3$ 选均值 $2$、以概率 $2/3$ 选均值 $-1$ 的 Gaussian 混合（条件方差均为 $1$）。其他两个独立坐标为中心、方差 $3$ 的 Gaussian，也独立于第一坐标。求 $u,\Pi,q$，并与匹配的 Maxwell 分布比较。

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3（局部不守恒不妨碍全局守恒）。** 在周期空间上由式（4.2）推出全空间的质量、动量、总能量守恒；再在一块固定子区域上写出动量的变化率，说明碰撞守恒不能推出子区域内动量不变。

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4（沿流线的压力与密度）。** 在光滑 Euler 解中证明 $D_t(p/\rho^\gamma)=0$。假设某条质点轨迹在一段时间上的速度散度恒为 $-a$（$a>0$），并已知其初始密度和压强，算出这条轨迹上的两项变化，不要求构造整个流场。

</div>

<div data-mb-exercise="ch04-ex05">

**练习 4.5（用一个周期模式检查声学速度）。** 对一维空间变化的线性声学方程，设 $\pi(x,0)=P\cos(kx)$，$w(x,0)=0$，$r(x,0)=\pi(x,0)/c_s^2$，其中 $k>0$ 且周期取为 $2\pi/k$。求 $\pi,w,r$ 并代回方程。若只改变 $r$ 的初值，又会发生什么？

</div>
