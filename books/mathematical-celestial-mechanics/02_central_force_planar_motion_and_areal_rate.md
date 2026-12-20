# 第二章　中心力运动的平面性与面积率

把两体的相对位置画成一支从原点 $O$ 出发的箭头。很短的一段时间里，箭头的端点从 $P$ 走到 $Q$。连接 $P,Q$，便得到一个三角形。即使两段时间里端点走过的弦一样长，两个三角形的面积也未必相等，因为原点到两条弦所在直线的距离可能不同。那么，把运动分成等长的时间段，凭什么期待箭头扫过相等的面积？在三维空间里，还有一个更早的问题：各个小三角形为什么会落在同一个平面内？这两个问题可以从同一个向量入手。它由相对位置和相对速度算出；当它不为零时，方向给出平面的法向，长度则决定单位时间扫过多少面积。

## 2.1 从相对坐标到角动量

前章的质心化简以两质点的质量 $m_1,m_2$ 恒定且为正、两质点只受彼此的力为条件。在同一惯性坐标系中，记两质点的位置为 $\mathbf x_1,\mathbf x_2$，所受的力为 $\mathbf F_1,\mathbf F_2$，且 $\mathbf F_2=-\mathbf F_1$。取相对位置 $\mathbf r=\mathbf x_1-\mathbf x_2$。由牛顿第二定律，两质点的加速度相减得到
$$
\ddot{\mathbf r}
=\left(\frac{1}{m_1}+\frac{1}{m_2}\right)\mathbf F_1,
\qquad
\mu\ddot{\mathbf r}=\mathbf F_1,
\qquad
\mu=\frac{m_1m_2}{m_1+m_2}.
$$
这里的 $\mu$ 是约化质量。相对坐标的原点表示两质点的位置重合，并不表示其中一个质点在惯性系中静止。

本章的时间区间至少含两个时刻。若区间包含端点，曲线的 $C^k$ 正则性要求各阶导数连续延伸到该端点，导数在端点取从区间内逼近的一侧。

**定义 2.1（非碰撞中心力轨道）。** 设 $I\subset\mathbb R$ 是至少含两个时刻的区间，$\mu>0$ 为常数，$f:(0,\infty)\to\mathbb R$ 连续。若 $\mathbf r:I\to\mathbb R^3$ 是 $C^2$ 曲线，对每个 $t\in I$ 都有 $\mathbf r(t)\ne\mathbf 0$，且满足
$$
\mu\ddot{\mathbf r}(t)=f(\|\mathbf r(t)\|)\frac{\mathbf r(t)}{\|\mathbf r(t)\|},
\tag{2.1}
$$
就称它为一条非碰撞中心力轨道。若 $I$ 含端点，端点处的导数从区间内取单侧值。函数 $f$ 给出带符号的径向力：正值表示力沿半径向外，负值表示向内，零值表示没有力。

**定义 2.2（相对角动量）。** 对任意定义在时间区间 $I$ 上的 $C^1$ 相对曲线 $\mathbf r:I\to\mathbb R^3$ 和常数 $\mu>0$，时刻 $t$ 的相对角动量定义为
$$
\mathbf L(t)=\mathbf r(t)\times\bigl(\mu\dot{\mathbf r}(t)\bigr).
\tag{2.2}
$$

径向力并不意味着速度不变。但把位置也纳入计算，就可以用上一个单看速度时容易漏掉的条件：加速度是位置向量的标量倍数。

**命题 2.3（角动量守恒）。** 设 $I$ 为时间区间，$\mu>0$ 为常数，$f:(0,\infty)\to\mathbb R$ 连续。若 $\mathbf r:I\to\mathbb R^3$ 为 $C^2$，在 $I$ 上处处非零且满足式 (2.1)，则式 (2.2) 定义的 $\mathbf L(t)$ 在整个 $I$ 上恒定。

**证明。** 叉积的乘积法则可以逐分量由普通的乘积法则得到。因此
$$
\dot{\mathbf L}
=\mu\,\dot{\mathbf r}\times\dot{\mathbf r}
+\mathbf r\times(\mu\ddot{\mathbf r})
=\mathbf 0.
$$
第一项是速度与自身的叉积。第二项中，由式 (2.1)，$\mu\ddot{\mathbf r}$ 是 $\mathbf r$ 的标量倍数，所以叉积也为零。任取 $I$ 中两个时刻，它们之间的闭区间仍在 $I$ 中。对 $\mathbf L$ 的三个分量分别应用中值定理，得到它们在这两个时刻的值相同。以后把这个常向量记为 $\mathbf L$。

## 2.2 哪一个平面

只在某一时刻看，两个不共线的向量——位置和速度——确实能张成一个平面。但只画这一幅图，不能判断后来的位置是否还在里面。守恒给出了一条贯穿整个时间区间的信息：每个时刻的位置都垂直于同一个向量。

**命题 2.4（固定的运动平面）。** 设 $I$ 为时间区间，$\mu>0$ 为常数，$f:(0,\infty)\to\mathbb R$ 连续。设 $\mathbf r:I\to\mathbb R^3$ 为处处非零且满足式 (2.1) 的 $C^2$ 曲线。若某个 $t_0\in I$ 的角动量 $\mathbf L=\mathbf L(t_0)$ 非零，则包含整条轨道的过原点平面唯一，且为
$$
P=\{\mathbf x\in\mathbb R^3:\mathbf L\cdot\mathbf x=0\}
=\operatorname{span}\{\mathbf r(t_0),\dot{\mathbf r}(t_0)\}.
$$

**证明。** 由命题 2.3，每个时刻的角动量都是 $\mathbf L$。叉积垂直于它的两个因子，所以 $\mathbf r(t)$ 和 $\dot{\mathbf r}(t)$ 都垂直于 $\mathbf L$。由于 $\mathbf L\ne\mathbf 0$，点积条件 $\mathbf L\cdot\mathbf x=0$ 是一个非零的齐次线性方程，它的解集是过原点的二维平面 $P$，且整条轨道都在其中。

又因为 $t_0$ 处的叉积非零，$\mathbf r(t_0)$ 和 $\dot{\mathbf r}(t_0)$ 线性无关，恰好张成 $P$。若另一个过原点的平面 $Q$ 也包含整条轨道，取它的单位法向量 $\mathbf m$，则在 $I$ 上有 $\mathbf m\cdot\mathbf r(t)=0$。求导得到 $\mathbf m\cdot\dot{\mathbf r}(t_0)=0$。因此 $Q$ 也包含这两个线性无关的向量，只能等于它们张成的 $P$。

这个结论也说明了质心坐标中的情形。按质心的定义，$\mathbf X=(m_1\mathbf x_1+m_2\mathbf x_2)/(m_1+m_2)$。减去 $\mathbf X$ 后，两质点的位置分别是 $\frac{m_2}{m_1+m_2}\mathbf r$ 和 $-\frac{m_1}{m_1+m_2}\mathbf r$，所以都在 $P$ 内。这里的平面性是关于相对位置或质心坐标的，不是说在任意惯性坐标系里两条绝对轨道都共面。

## 2.3 从小三角形到等时等面积

连接一段轨道的两个端点，得到的是弦。弦和两条端点半径围成的三角形，一般不是这段轨道扫过的扇形。若在中间多标记一些时刻，每对相邻半径就给出一个小三角形。为了让累加结果保留扫掠方向，先给平面选定一个单位法向量 $\mathbf n$。平面内的顶点依次为 $O,\mathbf u,\mathbf v$ 的三角形，其有向面积取为 $\frac12\mathbf n\cdot(\mathbf u\times\mathbf v)$。绝对值是通常的三角形面积，交换两个非原点顶点则改变符号。

**定义 2.5（有向扇形面积）。** 设 $P$ 是过原点的平面，$\mathbf n$ 是选定的单位法向量，$\mathbf r:I\to P$ 是时间区间 $I$ 上的 $C^1$ 曲线。对任意 $a,b\in I$，定义从 $a$ 到 $b$ 扫过的有向扇形面积为
$$
A_{\mathbf n}(a,b)=\frac12\int_a^b
\mathbf n\cdot\bigl(\mathbf r(s)\times\dot{\mathbf r}(s)\bigr)\,ds.
\tag{2.3}
$$
这里采用有向积分的约定：交换积分上下限，面积反号；上下限相同，面积为零。

**命题 2.6（三角和的极限）。** 设 $a<b$，$P$ 为过原点的平面，$\mathbf n$ 为其单位法向量，$\mathbf r:[a,b]\to P$ 为 $C^1$ 曲线。对任意分割 $\Pi=(a=t_0<t_1<\cdots<t_N=b)$，记最长的分段时长为 $|\Pi|$。当 $|\Pi|\to0$ 时，有向三角形面积之和
$$
S_\Pi=\frac12\sum_{j=0}^{N-1}
\mathbf n\cdot\bigl(\mathbf r(t_j)\times\mathbf r(t_{j+1})\bigr)
$$
趋于定义 2.5 中的 $A_{\mathbf n}(a,b)$。

**证明。** 把每一项中的 $\mathbf r(t_{j+1})$ 换成 $\mathbf r(t_{j+1})-\mathbf r(t_j)$，不改变叉积。再逐分量应用微积分基本定理，可得
$$
S_\Pi=\frac12\sum_{j=0}^{N-1}\int_{t_j}^{t_{j+1}}
\mathbf n\cdot\bigl(\mathbf r(t_j)\times\dot{\mathbf r}(s)\bigr)\,ds.
$$
在闭区间 $[a,b]$ 上，连续函数 $\|\dot{\mathbf r}\|$ 有最大值，记为 $M$。对 $s\in[t_j,t_{j+1}]$，积分速度得到 $\|\mathbf r(s)-\mathbf r(t_j)\|\le M|\Pi|$。所以把上式与式 (2.3) 逐段相减，并用 $|\mathbf n\cdot(\mathbf u\times\mathbf v)|\le\|\mathbf u\|\|\mathbf v\|$，得到
$$
|A_{\mathbf n}(a,b)-S_\Pi|\le \frac12 M^2(b-a)|\Pi|.
$$
右侧随 $|\Pi|$ 趋于零，与分割点怎样选无关。

这一定义按运动的先后累计面积。沿同一方向扫过同一片区域两次，要计入两次；反向扫过则带相反的符号。因此，有向扇形面积与所有扫到的点组成的区域面积不是同一个量。

**命题 2.7（恒定的面积率）。** 设 $I$ 为时间区间，$\mu>0$ 为常数，$f:(0,\infty)\to\mathbb R$ 连续。设 $\mathbf r:I\to\mathbb R^3$ 为处处非零且满足式 (2.1) 的 $C^2$ 曲线，并且某个时刻的角动量 $\mathbf L$ 非零。以 $\mathbf n=\mathbf L/\|\mathbf L\|$ 作为运动平面的正向法向量，则对任意 $a,b\in I$，
$$
A_{\mathbf n}(a,b)=\frac{\|\mathbf L\|}{2\mu}(b-a).
\tag{2.4}
$$
特别地，对每个固定的 $a\in I$，$A_{\mathbf n}(a,t)$ 随 $t$ 的变化率恒为 $\|\mathbf L\|/(2\mu)$。

**证明。** 由命题 2.3 和命题 2.4，角动量始终等于 $\mathbf L$，轨道始终在以 $\mathbf n$ 为法向量的平面内。由式 (2.2)，每个时刻都有 $\mathbf r\times\dot{\mathbf r}=\mathbf L/\mu$。代入定义 2.5，被积的面积率为
$$
\frac12\mathbf n\cdot(\mathbf r\times\dot{\mathbf r})
=\frac{\|\mathbf L\|}{2\mu}.
$$
积分得到式 (2.4)，再对终止时刻求导，得到所述变化率。

这就是等时等面积：采用同一个取向，两段时间只要一样长，扫过的有向面积就一样大。若把正向法向量换成 $-\mathbf n$，由式 (2.3)，面积和面积率都反号。

**例题 2.8（直线也可以扫出面积）。** 取 $\mu=2$，在 $\mathbb R$ 上令 $\mathbf r(t)=(1,t,1)$。检验它是否为非碰撞中心力轨道；若是，求其过原点的运动平面，并以角动量的方向定正向，求任意 $a<b$ 的有向扇形面积。

**解。** 由于 $\|\mathbf r(t)\|^2=2+t^2>0$，轨道不碰撞。又因为 $\ddot{\mathbf r}=\mathbf 0$，取连续函数 $f\equiv0$ 即满足式 (2.1)。按式 (2.2) 在 $t=0$ 处计算，
$$
\mathbf L(0)=2(1,0,1)\times(0,1,0)=(-2,0,2).
$$
由命题 2.3，这是整个轨道的角动量。由命题 2.4，过原点的运动平面是 $x=z$。由于 $\|\mathbf L\|=2\sqrt2$，命题 2.7 给出 $A_{\mathbf n}(a,b)=\frac{\sqrt2}{2}(b-a)$。

这里的轨道段正好是弦，所以扫过的区域确实是一个三角形。弦长为 $b-a$，弦所在的直线到原点的距离为 $\sqrt2$，底乘高的一半与计算结果一致。可见，沿直线走不等于沿半径走。整条直线还在平面 $z=1$ 内，但后者不经过原点，不在命题 2.4 的唯一性结论之内。

## 2.4 零角动量时，固定的是射线

若 $\mathbf L=\mathbf 0$，用角动量做法向量的办法失效了。但叉积为零仍有内容：在每一个非碰撞时刻，速度都与位置共线。关键是把这个逐时刻的条件变成对整段轨道的描述。

**命题 2.9（零角动量与径向运动）。** 设 $I$ 为时间区间，$\mu>0$ 为常数，$f:(0,\infty)\to\mathbb R$ 连续。设 $\mathbf r:I\to\mathbb R^3$ 为处处非零且满足式 (2.1) 的 $C^2$ 曲线。则某个时刻的角动量为零，当且仅当存在固定的单位向量 $\mathbf u_0$，使得
$$
\mathbf r(t)=\rho(t)\mathbf u_0,\qquad \rho(t)=\|\mathbf r(t)\|>0
\quad (t\in I).
$$
此时 $\mu\ddot\rho=f(\rho)$；在任何包含这条射线的平面内，任取一个单位法向量，有向扇形面积都为零。

**证明。** 若某个时刻的角动量为零，由命题 2.3，它在整个 $I$ 上都为零。因为 $\mathbf r(t)\ne\mathbf 0$，式 (2.2) 给出 $\dot{\mathbf r}(t)=\lambda(t)\mathbf r(t)$，其中 $\lambda(t)$ 是标量。对 $\rho^2=\mathbf r\cdot\mathbf r$ 求导，有 $\dot\rho=\lambda\rho$。于是
$$
\frac{d}{dt}\left(\frac{\mathbf r}{\rho}\right)
=\frac{\dot{\mathbf r}}{\rho}-\frac{\mathbf r\dot\rho}{\rho^2}
=\mathbf 0.
$$
逐分量应用中值定理，得 $\mathbf r/\rho$ 在区间 $I$ 上是同一个单位向量 $\mathbf u_0$。将 $\mathbf r=\rho\mathbf u_0$ 代入式 (2.1)，得到 $\mu\ddot\rho=f(\rho)$。

反过来，若 $\mathbf r=\rho\mathbf u_0$ 且 $\mathbf u_0$ 固定，则 $\dot{\mathbf r}=\dot\rho\mathbf u_0$，故每个时刻的角动量都为零。在任何包含该射线的平面内，式 (2.3) 的被积函数都为零。这样的平面不唯一：在 $\mathbf u_0^\perp$ 内取两个线性无关的方向，分别与 $\mathbf u_0$ 张成平面，就得到两个不同的选择。

**例题 2.10（径向折返与碰撞）。** 取 $\mu=1$、$f(\rho)=-\rho$，考察 $I=(-\pi/2,\pi/2)$ 上的 $\mathbf r(t)=(\cos t,0,0)$。说明它怎样沿射线运动。若把力延拓到原点，并让同一条曲线继续运动，固定射线的结论还成立吗？

**解。** 在 $I$ 上，$\rho(t)=\cos t>0$，且 $\ddot{\mathbf r}=-\mathbf r$，所以式 (2.1) 成立。位置和速度都沿 $x$ 轴，角动量为零。距离的变化率 $\dot\rho=-\sin t$ 在 $t<0$ 时为正，在 $t>0$ 时为负。因此质点先向外走，在 $t=0$ 瞬时静止，再向内走；它始终留在同一条射线上。

把力写成全空间上的力场 $\mathbf F(\mathbf x)=-\mathbf x$，同一公式给出的曲线在整个 $\mathbb R$ 上仍满足 $\ddot{\mathbf r}=\mathbf F(\mathbf r)$，角动量也仍为零。但它在 $t=\pi/2$ 经过原点，而 $t=0$ 与 $t=\pi$ 的位置在两条相反的射线上。这是去掉非碰撞条件后，零角动量不再保证固定射线的反例。命题 2.9 的证明中，正是在原点无法取单位方向 $\mathbf r/\|\mathbf r\|$。

## 习题

[查看本章题解](SOLUTIONS.md#第二章)

<div data-mb-exercise="ch02-ex01">

**练习 2.1**　质量分别为 $2,6$ 的两质点，其相对运动为一条非碰撞中心力轨道，时间区间包含 $[0,2]$。已知 $\mathbf r(0)=(1,1,0)$，$\dot{\mathbf r}(0)=(0,1,1)$。求约化质量、角动量和过原点的运动平面。若选 $\mathbf n=(-1,1,-1)/\sqrt3$ 为正向法向量，求 $A_{\mathbf n}(0,2)$。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2**　设 $\mathbf r(t)=(2\cos t,2\sin t,0)$，$0\le t\le4\pi$，取 $\mathbf n=(0,0,1)$。用定义 2.5 求有向扇形面积 $A_{\mathbf n}(0,4\pi)$。将它分别与扫过的点集 $\{s\mathbf r(t):0\le s\le1,\ 0\le t\le4\pi\}$ 的普通面积、原点和两个端点组成的三角形面积比较。

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3**　在命题 2.7 的条件下，设在闭子区间 $[a,b]\subset I$（$a<b$）内可以写成
$$
\mathbf r(t)=\rho(t)\bigl(\cos\theta(t)\,\mathbf e_1+
\sin\theta(t)\,\mathbf e_2\bigr),
$$
其中 $\rho=\|\mathbf r\|$，$\theta$ 为 $C^1$ 实值函数，$\mathbf e_1,\mathbf e_2$ 是满足 $\mathbf e_1\times\mathbf e_2=\mathbf L/\|\mathbf L\|$ 的平面正交单位基。证明 $\rho^2\dot\theta=\|\mathbf L\|/\mu$。若整段上 $\rho(t)\ge R>0$，给出 $\theta(b)-\theta(a)$ 的上界并说明何时取等号。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4**　设 $\mathbf r:I\to P$ 是一条 $C^2$ 非碰撞曲线，$I$ 为时间区间，$P$ 是过原点的平面。证明：如果在固定取向下面积率恒定，则加速度是位置向量的标量倍数。这是否足以推出式 (2.1) 中那种只依赖距离的力？检验 $I=(-1,2)$ 上的曲线
$$
\rho(t)=2+t^3-t,\qquad
\theta(t)=\int_0^t\frac{ds}{\rho(s)^2},\qquad
\mathbf r(t)=\rho(t)(\cos\theta(t),\sin\theta(t),0).
$$

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5**　设一条定义在 $(a,b)$ 上的非碰撞中心力轨道具有非零角动量 $\mathbf L$，其中 $b$ 有限。若整个区间内有 $\|\dot{\mathbf r}(t)\|\le V$，其中 $V>0$，给出 $\|\mathbf r(t)\|$ 的统一正下界。若不假定速度有界，而是知道当 $t\uparrow b$ 时 $\|\mathbf r(t)\|\to0$，证明速度大小趋于无穷，并说明这条曲线为什么不能以原时间参数作 $C^1$ 延拓。

</div>
