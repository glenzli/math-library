# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1。** 由定义 1.2，
$$
M=4\,\text{kg},\qquad \mu=\frac{1\cdot3}{4}\,\text{kg}=\frac34\,\text{kg}.
$$
初始质心位置沿 $e_1$，坐标为 $(1\cdot6+3\cdot2)/4=3$ 米。用同样的权重计算速度，得到 $(1\cdot5+3\cdot1)/4=2$ 米每秒。由命题 1.4，
$$
R(t)=\bigl(3\,\text{m}+(2\,\text{m}\,\text{s}^{-1})t\bigr)e_1
\qquad(t\in I).
$$
将原位置和原速度分别相减，得 $r(0)=4\,\text{m}\,e_1$，$\dot r(0)=4\,\text{m}\,\text{s}^{-1}e_1$。

直接用两原速度计算，
$$
T(0)=\left(\frac12\cdot1\cdot5^2+\frac12\cdot3\cdot1^2\right)\text{J}
=14\,\text{J}.
$$
用命题 1.5 分解，则
$$
T(0)=\left(\frac12\cdot4\cdot2^2+\frac12\cdot\frac34\cdot4^2\right)\text{J}
=(8+6)\,\text{J}=14\,\text{J}.
$$

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2。** 用方程（1.1）代入 $S_\lambda$ 的二阶导数，得到
$$
\ddot S_\lambda(t)
=\left(\frac{\lambda}{m_1}-\frac{1-\lambda}{m_2}\right)F(r(t))
=\frac{M\lambda-m_1}{m_1m_2}F(r(t)).
$$
若 $S_\lambda$ 的速度恒定，则 $\ddot S_\lambda(t_*)=0$。因为 $F(r(t_*))\ne0$，其标量系数必须为零，于是 $\lambda=m_1/M$。反之，这个权重使系数为零，故 $\ddot S_\lambda$ 在整个 $I$ 上为零，逐分量应用中值定理便得速度恒定。事实上，这时 $S_\lambda$ 正是定义 1.2 中的 $R$。

若沿轨迹始终有 $F(r(t))=0$，上式对任意 $\lambda$ 都给出 $\ddot S_\lambda=0$。这时恒速并不能选出唯一的权重。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3。** 令 $\omega=\sqrt{k/\mu}>0$。由于 $F(r)=-kr$，命题 1.4 给出 $R\equiv0$ 和 $\ddot r=-\omega^2r$。函数
$$
r(t)=a\cos(\omega t)e_1
$$
满足给定初值，求两次导数也满足该线性方程。若有另一条相对轨迹，两者之差 $w$ 满足同一线性方程而初值为零。按例题 1.7 的计算，$\|\dot w\|^2+\omega^2\|w\|^2$ 的导数为零，由初值得该量恒为零，故 $w=0$。

这条曲线在 $0$ 两侧最近的零点分别是 $-\pi/(2\omega)$ 和 $\pi/(2\omega)$。因此最大不碰撞开区间是
$$
I_{\max}=\left(-\frac{\pi}{2\omega},\,\frac{\pi}{2\omega}\right).
$$
在这个区间内，命题 1.4 保证用逆式构造出的原轨迹是二体解。任何更大的、包含 $0$ 的开区间都会纳入至少一个零点；由上面的唯一性计算，相对轨迹在那里不能改用别的曲线来避开零点。

按命题 1.6，在 $I_{\max}$ 上可用初值计算相对能量：
$$
E_{\mathrm{rel}}=\frac12\mu\|\dot r(0)\|^2+\frac12 k\|r(0)\|^2
=\frac12ka^2.
$$
余弦公式虽能跨过端点，但在端点给出 $q_1=q_2$。如果把线性力公式扩展到零向量，就得到了一个允许碰撞构型的不同模型，而不是原模型在全时间轴上的解。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4。** 势 $V$ 在 $D$ 上为 $C^1$，且处处为正。由命题 1.6，沿所给解有
$$
E=\frac12\mu\|\dot r(t)\|^2+\frac{A}{\|r(t)\|}
\ \ge\ \frac{A}{\|r(t)\|}>0.
$$
因此对每个 $t\in I$，
$$
\|r(t)\|\ge \frac{A}{E}>0.
$$
没有一列解区间内的时刻能使相对位置趋于零。由于 $\mu>0$，下界在某时刻取等号，当且仅当该时刻 $\dot r(t)=0$。

但相对速度瞬时为零不表示相对位置会保持不变。将 $V$ 写成 $A(r\cdot r)^{-1/2}$ 并求梯度，再用命题 1.4，得
$$
\mu\ddot r=-\nabla V(r)=\frac{A}{\|r\|^3}r.
$$
右端在 $D$ 上从不为零，因此即使在等号成立的时刻，相对加速度也不为零，$r$ 不可能在该时刻的某个邻域内保持常值。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5。** 链式法则给出
$$
\frac{dE_{\mathrm{rel}}}{dt}
=\dot r\cdot\bigl(\mu\ddot r+\nabla V(r)\bigr).
$$
在一个时间区间上，能量恒定等价于这个点积处处为零。它只要求括号内的向量与速度正交，并不要求该向量为零；相对方程则要求后者。

取
$$
r(t)=a\bigl(\cos(\omega t)e_1+\sin(\omega t)e_2+e_3\bigr),
\qquad t\in\mathbb R.
$$
代入 $t=0$ 并求一次导数，得到所要求的两个初值。由于 $\|r(t)\|^2=2a^2$，曲线不碰撞；又有 $\|\dot r(t)\|^2=a^2\omega^2$，所以相对能量恒为 $\frac32ka^2$。然而，
$$
\ddot r=-\omega^2(r-ae_3),\qquad
\mu\ddot r+\nabla V(r)=kae_3\ne0.
$$
这个非零向量始终垂直于速度，正好解释了能量为何仍然恒定。

取 $R\equiv0$，由命题 1.3 的逆式得到 $q_1=(m_2/M)r$、$q_2=-(m_1/M)r$。它们是 $C^2$ 不碰撞曲线，质心也确实静止，但相对方程不成立。由命题 1.4 的必要性，这两条曲线不可能满足原二体方程（1.1）。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解。** 由约化质量公式，
$$
\mu=\frac{2\cdot6}{2+6}=\frac32.
$$
按式 (2.2)，
$$
\mathbf L(0)=\frac32(1,1,0)\times(0,1,1)
=\frac32(1,-1,1).
$$
轨道是非碰撞中心力轨道，所以由命题 2.3，此向量在整个时间区间内恒定。它不为零，故由命题 2.4，过原点的运动平面为 $x-y+z=0$。给定的 $\mathbf n$ 与 $\mathbf L$ 方向相反。根据命题 2.7 及式 (2.3) 的取向规则，
$$
A_{\mathbf n}(0,2)
=-\frac{\|\mathbf L\|}{2\mu}(2-0)
=-\sqrt3.
$$

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解。** 求导得 $\dot{\mathbf r}(t)=(-2\sin t,2\cos t,0)$，所以
$$
\mathbf r(t)\times\dot{\mathbf r}(t)
=\bigl(0,0,4\cos^2t+4\sin^2t\bigr)=(0,0,4).
$$
代入定义 2.5：
$$
A_{\mathbf n}(0,4\pi)=\frac12\int_0^{4\pi}4\,dt=8\pi.
$$
这段时间内，半径方向绕了两圈。每个方向至少出现一次，而 $s\in[0,1]$ 给出该方向上从原点到半径 $2$ 的所有点。因此扫过的点集是半径为 $2$ 的闭圆盘，普通面积为 $4\pi$。两端位置都是 $(2,0,0)$，所以端点三角形退化，面积为零。三个结果不同：积分记录两次扫掠，点集只记录是否扫到，而端点三角形没有记录中间的运动。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解。** 记 $\mathbf n=\mathbf L/\|\mathbf L\|$，并令
$$
\mathbf u=\cos\theta\,\mathbf e_1+\sin\theta\,\mathbf e_2,\qquad
\mathbf w=-\sin\theta\,\mathbf e_1+\cos\theta\,\mathbf e_2.
$$
由叉积的双线性，$\mathbf u\times\mathbf w=(\cos^2\theta+\sin^2\theta)\mathbf n=\mathbf n$。又有 $\dot{\mathbf u}=\dot\theta\,\mathbf w$，所以
$$
\mathbf r\times\dot{\mathbf r}
=(\rho\mathbf u)\times(\dot\rho\,\mathbf u+\rho\dot\theta\,\mathbf w)
=\rho^2\dot\theta\,\mathbf n.
$$
命题 2.7 的条件保证命题 2.3 可用，由式 (2.2) 得 $\mathbf r\times\dot{\mathbf r}=\mathbf L/\mu$。取与 $\mathbf n$ 的点积，得到 $\rho^2\dot\theta=\|\mathbf L\|/\mu$。

因为 $\rho(t)\ge R$，
$$
\theta(b)-\theta(a)
=\int_a^b\frac{\|\mathbf L\|}{\mu\rho(t)^2}\,dt
\le \frac{\|\mathbf L\|}{\mu R^2}(b-a).
$$
若 $\rho$ 在某个时刻严格大于 $R$，由连续性，它也在一段正长度的子区间上严格大于 $R$。因 $\|\mathbf L\|>0$，积分不等式便严格。反之，若 $\rho(t)=R$ 在整段成立，被积函数处处达到上界。因此等号成立当且仅当 $\rho\equiv R$ 于 $[a,b]$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解。** 设固定取向的单位法向量为 $\mathbf n$。由定义 2.5 和微积分基本定理，面积率为 $\tfrac12\mathbf n\cdot(\mathbf r\times\dot{\mathbf r})$。由于 $\mathbf r,\dot{\mathbf r}$ 都在 $P$ 内，$\mathbf r\times\dot{\mathbf r}$ 是 $\mathbf n$ 的标量倍数。面积率恒定就意味着这个向量恒定。求导得 $\mathbf r\times\ddot{\mathbf r}=\mathbf 0$；因为 $\mathbf r\ne\mathbf 0$，加速度必为位置向量的标量倍数。

但这个倍数未必只由距离决定。对题给曲线，当 $-1<t\le1$ 时，$|t(t^2-1)|\le1$，故 $\rho(t)\ge1$；当 $1<t<2$ 时，$\rho(t)>2$。因此积分定义的 $\theta$ 光滑，曲线处处非碰撞。取 $\mathbf n=(0,0,1)$，按练习 2.3 题解中的叉积计算（其中的叉积恒等式不需要力学方程），有
$$
\mathbf n\cdot(\mathbf r\times\dot{\mathbf r})=\rho^2\dot\theta=1.
$$
故面积率恒为 $1/2$。记 $\mathbf u=(\cos\theta,\sin\theta,0)$、$\mathbf w=(-\sin\theta,\cos\theta,0)$，则 $\dot{\mathbf u}=\dot\theta\,\mathbf w$，$\dot{\mathbf w}=-\dot\theta\,\mathbf u$。对 $\dot{\mathbf r}=\dot\rho\,\mathbf u+\rho\dot\theta\,\mathbf w$ 再求一次导，取 $\mathbf u$ 方向的分量，得到
$$
\mathbf u\cdot\ddot{\mathbf r}
=\ddot\rho-\rho\dot\theta^2
=6t-\rho^{-3}.
$$
$t=0$ 和 $t=1$ 时的距离同为 $2$，但径向加速度分别为 $-1/8$ 和 $6-1/8$。若式 (2.1) 对某个常数 $\mu>0$ 和某个函数 $f$ 成立，则这两个值都必须等于 $f(2)/\mu$，矛盾。因此，恒定面积率能推出加速度沿径向，却不能推出径向力只依赖距离。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解。** 由命题 2.3，$\mathbf L$ 是同一个非零向量。由式 (2.2) 和叉积的长度估计，对每个 $t\in(a,b)$，
$$
0<\|\mathbf L\|\le\mu\|\mathbf r(t)\|\,\|\dot{\mathbf r}(t)\|.
$$
若 $\|\dot{\mathbf r}(t)\|\le V$，则
$$
\|\mathbf r(t)\|\ge\frac{\|\mathbf L\|}{\mu V}>0.
$$
若 $\|\mathbf r(t)\|\to0$，则同一估计给出
$$
\|\dot{\mathbf r}(t)\|\ge\frac{\|\mathbf L\|}{\mu\|\mathbf r(t)\|}
\longrightarrow+\infty
\qquad (t\uparrow b).
$$
若存在以原时间参数定义、包含时刻 $b$ 的 $C^1$ 延拓，其导数在 $b$ 连续，因而在 $b$ 的一侧邻域内有界。这与上式矛盾。障碍不是不能给位置赋极限值，而是不能让速度连续地延拓到该时刻。

</div>
