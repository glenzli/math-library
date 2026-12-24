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


## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** 以 $xy$ 平面的正向为 $+z$，初始值给 $\mathbf h=(0,0,2)$，故 $h=2$、$p=h^2/\kappa=1$。能量是

$$
\varepsilon=\tfrac12[(1/2)^2+1^2]-4/2=-\tfrac{11}{8}.
$$

式 (3.6) 中 $\dot{\mathbf r}\times\mathbf h=(2,-1,0)$，所以

$$
\mathbf e=(2,-1,0)/4-(1,0,0)=(-1/2,-1/4,0).
$$

它的模为 $\sqrt5/4<1$，与式 (3.5) 的 $e^2=5/16$ 一致。轨道为椭圆，最近距离 $1/(1+\sqrt5/4)=4/(4+\sqrt5)$，最远距离 $4/(4-\sqrt5)$。初始的径向速率 $\dot\rho=\dot{\mathbf r}\cdot(\mathbf r/\rho)=1/2>0$，所以此时正在离开原点。最近点在 $\mathbf e$ 的方向，而不是在初始的位置方向。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** $p=6,e=2$，条件 $1+2\cos\nu>0$ 给出包含零的最大角区间 $(-2\pi/3,2\pi/3)$。由 $h^2=\kappa p$ 和式 (3.5)，

$$
h=3\sqrt2,\qquad
\varepsilon=\frac{3^2}{2(3\sqrt2)^2}(2^2-1)=\frac34 .
$$

最近距离 $p/(1+e)=2$。因为 $d=p/(e^2-1)=2$，命题 3.2 的直角式为

$$
\frac{(x-4)^2}{4}-\frac{y^2}{12}=1.
$$

未平方前必须满足 $p-e x>0$，故只取左分支 $x\le 2$，舍去右分支 $x\ge 6$。在两个角区间端点，$\rho\to\infty$，能量式 $\|\dot{\mathbf r}\|^2=2(\varepsilon+\kappa/\rho)$ 给速度大小趋向 $\sqrt{3/2}$。这并不意味着两个端点处速度的方向相同。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 用 $\rho\dot\theta=h/\rho$ 分开径向和切向速度，能量可写为

$$
\varepsilon
=\frac12\dot\rho^2+\frac{h^2}{2\rho^2}-\frac{\kappa}{\rho}
=\frac12\dot\rho^2+\frac{h^2}{2}
  \left(\frac1\rho-\frac{\kappa}{h^2}\right)^2
-\frac{\kappa^2}{2h^2}.
$$

因此下界为 $-\kappa^2/(2h^2)$，等号恰在 $\dot\rho=0$、$\rho=p=h^2/\kappa$ 时成立。由于能量和 $h$ 都守恒，某一刻取等号就迫使每一刻都取等号，故是半径 $p$ 的圆。此时只有切向速度，其大小为 $h/p=\kappa/h$。这也是给定角动量下距离不必为零、能量仍有有限下界的原因。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 所给面积率为 $\rho^2\dot\nu/2=\alpha$，取 $h=2\alpha>0$，可用真近点角代替时间。对 $w=(1+e\cos\nu)/p$ 直接求导得 $w''+w=1/p$。由命题 3.1 中的径向计算，切向加速度为零，径向加速度为 $-h^2 w^2(w''+w)=-h^2/(p\rho^2)$，所以

$$
\kappa=\frac{h^2}{p}=\frac{4\alpha^2}{p}.
$$

这个结论是在该曲线访问的位置上算出的；在从未访问的距离处，即使另外添加只在那里非零的径向力，也不改变眼前这条曲线。因此仅从这条轨道与它的计时，不能验证全空间的力律。特别地，若轨道为圆，仅核验了一个距离处的径向加速度。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** 将初始时刻取为 $0$。由命题 2.9，非碰撞区间内运动留在固定射线上。零能量给 $\tfrac12\dot\rho^2=\kappa/\rho$；初始向内，而且 $\dot\rho$ 不会取到零，故取负号 $\dot\rho=-\sqrt{2\kappa/\rho}$。于是 $d(\rho^{3/2})/dt=-\tfrac32\sqrt{2\kappa}$。积分得到

$$
\rho(t)=\left(\rho_0^{3/2}-\tfrac32\sqrt{2\kappa}\,t\right)^{2/3},
\qquad 0\le t<t_*=\frac{2\rho_0^{3/2}}{3\sqrt{2\kappa}}.
$$

在此区间内距离为正，求导也核对了 $\ddot\rho=-\kappa/\rho^2$。当 $t\uparrow t_*$，$\rho$ 趋零而速度大小 $\sqrt{2\kappa/\rho}$ 趋无穷。若能以原时刻作 $C^1$ 延拓，速度在延拓端点附近必须有界，与此矛盾。这个初值的 $h$ 为零，不能引用前面的正角动量抛物线结论。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 半短轴 $b=5\sqrt{1-9/25}=4$，平均角速度尺度 $n=\sqrt{5/5^3}=1/5$。把 $\chi=\pi/2$ 代入 (4.1) 得 $(x,y)=(-3,4)$，距离 $\rho=5$。按 (4.2) 或直接把坐标除以距离，得到 $\cos\nu=-3/5,\ \sin\nu=4/5$，所以真近点角在第二象限。Kepler 方程给

$$
t-t_{\mathrm p}=\frac{\pi/2-3/5}{n}=5\pi/2-3,\qquad
\frac{t-t_{\mathrm p}}{T}=\frac{\pi/2-3/5}{2\pi}
=\frac14-\frac{3}{10\pi}.
$$

尽管偏近点角恰走过 $\pi/2$，所用时间小于四分之一周期。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 用式 (4.4) 分别写周期再相除，引力常数 $G$ 约掉，

$$
\frac{T_B}{T_A}
=\left(\frac{a_B}{a_A}\right)^{3/2}
 \sqrt{\frac{M_A}{M_B}}.
$$

按 $a_B=4a_A$、$M_B=4M_A$ 代入得 $4^{3/2}/\sqrt4=4$；若总质量相同就是 $8$。推导周期时积分的是相对位移扫过的面积，力式 $\ddot{\mathbf r}=-G M\mathbf r/\|\mathbf r\|^3$ 也是相对方程。按式 (1.2)，在质心坐标中某一体的轨道是相对椭圆按另一体的质量占比缩放后的椭圆。缩放不改变时间周期，但那条椭圆的半长轴并不是相对方程所需的 $a$。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 初始区间 $[1.5,2.5]$ 夹住解，比较的是 $F_{1/2}(\chi)=\chi-\frac12\sin\chi$ 与 $2$。

| 步数 | 中点 | 函数值（近似） | 保留区间 |
| --- | --- | --- | --- |
| 1 | $2$ | $1.54535<2$ | $[2,2.5]$ |
| 2 | $2.25$ | $1.86096<2$ | $[2.25,2.5]$ |
| 3 | $2.375$ | $2.02816>2$ | $[2.25,2.375]$ |

只用命题 4.3 的统一区间界，要满足 $\tfrac12\,2^{-N}\le10^{-5}$，即 $2^N\ge50000$。由于 $2^{15}=32768<50000<65536=2^{16}$，需要按界安排 $16$ 步。这个结论不排除某个特定时刻的真实中点误差更早达到阈值。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** $F_{0.99}(0)=0$，由严格递增性，真实解就是 $\chi=0$。候选的残差为

$$
F_{0.99}(0.02)-0
=0.02-0.99\sin(0.02)
\simeq 2.01320\times10^{-4}.
$$

把残差的模除以 $1-0.99$，得角误差上界约 $0.0201320$ 弧度（真误差为 $0.02$ 弧度）。一般地，$F_e'(0)=1-e>0$，由反函数的求导公式，$\frac{d\chi}{d\ell}(0)=1/(1-e)$。任何全域 Lipschitz 常数都不小于反函数在零点的导数模，因而随 $e\uparrow1$ 必须变大。并不是每个时刻都这样敏感；这里的恶化发生在最近点附近。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 两个时刻给出的平近点角是 $\ell_-=\pi-n\Delta$ 与 $\ell_+=\pi+n\Delta=2\pi-\ell_-$。因 $\sin(2\pi-\chi)=-\sin\chi$，有

$$
F_e(2\pi-\chi)=2\pi-F_e(\chi).
$$

解唯一，所以对应偏近点角满足 $\chi_+=2\pi-\chi_-$。由式 (4.1)，余弦不变、正弦反号，于是两点的 $x$ 相同、$y$ 互反，是关于长轴的镜像；也就有相同的焦点距离。$\Delta=0$ 时两点都是 $\chi=\pi$ 的远点，距离 $a(1+e)$。$\Delta=T/2$ 时，前后分别是 $\chi=0,2\pi$，两者是同一个近点，分别处于这一圈的起止时刻。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。** 在 $\dot q=0$ 的时刻，$\dot X=RJq$。旋转和 $J$ 都保长度，所以惯性速度大小为 $|q|$。由定义，
$$
E=\tfrac12|q|^2-U(q),\qquad
L=q\times Jq=|q|^2,\qquad
C=|q|^2+2U(q)=2(L-E).
$$
一般此时 $\ddot q=\nabla\Omega(q)$ 并不为零，速度会立即改变。要让 $q$ 维持常值，须有 $\nabla\Omega(q)=0$；反过来，在这样的点，常值轨迹的确满足方程，所以由局部唯一性它就是静止初态的演化。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** 对两个三角点，$r_1=r_2=1$，所以 $U=1$。且 $|q|^2=(1/2-\mu)^2+3/4=1-\mu+\mu^2$。取 $\dot q=0$ 得
$$
C_{\rm tri}=|q|^2+2U=3-\mu+\mu^2.
$$
导数 $-1+2\mu$ 在 $0<\mu<1/2$ 为负，故严格递减到等质量端点的 $11/4$。在 $\mu=1/2$，中间点为原点、$U=2$，所以 $C_{L_1}=4$，高于三角点的值。守恒常量不同是因为这几处既有不同的引力势，也有不同的旋转坐标半径。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** 质量相等且主星在 $\pm1/2$，故 $\Omega(x,0)$ 是偶函数，$\Omega_x(x,0)$ 为奇函数，于是两个唯一的外侧根互为相反数。取右侧 $x=1$，
$$
\Omega_x(1,0)=1-\frac{1/2}{(3/2)^2}-\frac{1/2}{(1/2)^2}=-\frac{11}{9}<0;
$$
取 $x=3/2$，
$$
\Omega_x(3/2,0)=\frac32-\frac{1/2}{2^2}-\frac{1/2}{1^2}=\frac78>0.
$$
由连续性及右区间里 $\Omega_x$ 严格递增，右外点唯一并在 $(1,3/2)$。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。** 势函数关于 $y=0$ 对称，故 $\nabla\Omega(Tq)=T\nabla\Omega(q)$。此外 $JT=-TJ$。令 $q_*(t)=Tq(-t)$，有 $\dot q_*=-T\dot q(-t)$、$\ddot q_*=T\ddot q(-t)$，所以
$$
\ddot q_*+2J\dot q_*
=T(\ddot q+2J\dot q)(-t)=\nabla\Omega(q_*).
$$
$T$ 保长度且保持势不变，故 Jacobi 常量也不变。若只反转时间，速度变号而旋转算子 $J$ 不变，速度项就会单独改变；若只反射位置，$J$ 与反射反交换，同样会给速度项多出一个负号。两种变换配合才恢复方程。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解。** 在中间区间内 $\Omega(x,0)$ 严格凸且在 $x=0$ 有唯一极小值 $\Omega(0,0)=2$。故只要 $0<|x|<1/2$，就有 $2\Omega(x,0)>4$，该位置属于 $\mathcal A_4$，且相容初速度的长度为 $\sqrt{2\Omega(x,0)-4}>0$。但原点的梯度为零，以零速度出发的常值曲线满足方程，且光滑向量场的解唯一，所以这一初态不会到达任何这些位置。它们甚至通过该 $x$ 轴段和原点连在可允集中，依然不能说明从某个给定初态可到所有同分支的位置。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解。** 两个距离均为 $1/2$，故 $S=(1/2)/(1/2)^3+(1/2)/(1/2)^3=8$，共线 Hessian 为 $H=\operatorname{diag}(17,-7)$。于是 $s=\lambda^2$ 满足 $s^2-6s-119=0$，解为 $s=3\pm8\sqrt2$。正根给指数增长率 $\sqrt{3+8\sqrt2}$，负根给有界模式的振荡频率 $\sqrt{8\sqrt2-3}$。两类模式共存，某些特定初态可以只落在振荡部分，但整个平衡的线性系统仍有无界解。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解。** 用 $H_{12}=3[(1-\mu)(d_1)_x(d_1)_y+\mu(d_2)_x(d_2)_y]$，上点为 $(3\sqrt3/4)(1-2\mu)$，下点取相反数（等质量时两者都是零）。对角元不变，所以迹不变，行列式只含交叉项的平方，也不变，由 (6.2) 得同一特征多项式。反射加时间反转把一条 $L_4$ 附近的解（包括相应反射、反号的速度）送到 $L_5$ 附近；沿该对应，时间正向的增长方向会与倒时间的增长对应到另一点，不是简单地只镜像每个时刻就保持原来的时间演化。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解。** 将 $s=-\omega^2$ 代入 (6.3)，得 $\omega_{\rm fast}^2+\omega_{\rm slow}^2=1$ 和 $\omega_{\rm fast}^2\omega_{\rm slow}^2=27\mu(1-\mu)/4$。因为 $\omega_{\rm fast}^2$ 是两根较大者、至少 $1/2$，当 $\mu\downarrow0$ 时，积趋零使慢频率平方趋零；由和固定，快频率平方趋一。所以
$$
\frac{\omega_{\rm slow}^2}{\mu}
=\frac{27(1-\mu)}{4\omega_{\rm fast}^2}\longrightarrow\frac{27}{4},
$$
开正平方根得到 $\omega_{\rm slow}/\sqrt\mu\to\sqrt{27}/2$。$\mu=0$ 本身使根退化，不能据此把有两颗正质量主星的稳定结论延伸到那个模型。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解。** 位置特征矩阵的第一行为 $(\lambda_0^2-A,-2\lambda_0-B)$，与所给向量 $\xi_0$ 的乘积是零。这个行非零，因为 $\lambda_0$ 是非零纯虚数而 $B$ 实，所以 $\xi_0$ 也非零。行列式为零，第二行是第一行的倍数或零，故整个矩阵乘它都为零。对应相空间特征向量为 $w_0=(\xi_0,\lambda_0\xi_0)^{\mathsf T}$。位置核只有一维，算上速度也仍只有一个复特征方向；代数重数却为二。因此另一个方向来自广义特征向量 $w_1$，一般解包含 $e^{\lambda_0 t}(w_1+t w_0)$，不能化成两条独立的单纯振荡解。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解。** 设任意 $r>0$，取 $\xi=r e$，$\dot\xi=r\sqrt h\,e$。此时动能项为 $r^2h/2$，二次势项也为 $r^2h/2$，故守恒二次型取零，但相空间欧氏范数为 $r\sqrt{1+h}$，随 $r$ 可任意大。取 $r$ 很小时同样得到极小的非零状态且二次型为零，所以从常量等于零，不能同时读出幅度小或大。这仅说明这个不定守恒量不能控制大小；它没有构造一条从小扰动自行长成大扰动的轨迹，也没有排除在稳定质量比下的全体有界性。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解答。** 由 $h^2=\kappa a(1-e^2)$，有 $a=4/3$。因此
$$
J_r=\sqrt{4/3}-1=\frac2{\sqrt3}-1,\qquad
\Omega_r=\Omega_\theta=\sqrt{\frac{\kappa}{a^3}}=\frac{3\sqrt3}{8},\qquad
T_r=\frac{16\pi}{3\sqrt3}.
$$
两频率相同，不是说瞬时转速恒定；$e=1/2$ 时，靠近近心点仍然转得较快。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解答。** 代 $\varepsilon=-\kappa^2/(2h^2)+\delta$ 到 (7.4)，得到
$$
J_r=h\left[\left(1-\frac{2h^2\delta}{\kappa^2}\right)^{-1/2}-1\right]
=\frac{h^3}{\kappa^2}\delta+O(\delta^2).
$$
圆半径 $\rho_0=h^2/\kappa$ 使 $U_h'=0$，直接算
$$
U_h''(\rho_0)=3h^2/\rho_0^4-2\kappa/\rho_0^3=\kappa^4/h^6.
$$
所以 $\ddot{\delta\rho}=-U_h''(\rho_0)\delta\rho$ 的径向频率为 $\kappa^2/h^3$，与作用量斜率的倒数一致。这个频率属于圆轨道附近的线性化，而非圆轨道上可见的往返。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解答。** $J_r+h=\sqrt{\kappa a}=8$，所以两条轨道都取 $a=16$。由 $e^2=1-(h/8)^2$，$h=4$ 时 $e=\sqrt3/2$，$h=4\sqrt3$ 时 $e=1/2$。两者周期均为 $2\pi\sqrt{16^3/4}=64\pi$，每个径向周期都转过 $2\pi$。较大角动量对应较小径向作用量，两者之和未变；能量、半长轴及周期因而不必改变。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解答。** 在 $\varepsilon\in(-\kappa^2/(2h^2),0)$ 上，
$$
\partial_\varepsilon J_r=\kappa(-2\varepsilon)^{-3/2}>0,\qquad
\partial_\varepsilon^2 J_r=3\kappa(-2\varepsilon)^{-5/2}>0.
$$
向左端趋近时，$J_r\to0$，而 $T_r=2\pi\partial_\varepsilon J_r\to 2\pi h^3/\kappa^2$，正是小径向振动所趋向的有限周期。向零能量趋近时，$J_r$ 与 $T_r$ 都趋无穷。两端不能当成仍有两个单根转向点的椭圆直接代入。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解答。** 这里 $\ddot\rho=h^2/\rho^3-\omega^2\rho$，且 $\dot\rho^2=2\varepsilon-h^2/\rho^2-\omega^2\rho^2$。所以
$$
s''=2\dot\rho^2+2\rho\ddot\rho=4\varepsilon-4\omega^2s .
$$
非圆时 $s$ 有一支非零的 $2\omega$ 振动；因 $\rho>0$，它与 $\rho$ 的径向周期同为 $\pi/\omega$。由 (7.2)，$\partial_\varepsilon J_r=1/(2\omega)$。圆半径满足 $\rho_0^2=h/\omega$，最低能量为 $\omega h$，靠近它时积分区间缩成一点、径向动量趋零，因此 $J_r\to0$。积分得
$$
J_r=\frac{\varepsilon-\omega h}{2\omega}.
$$
固定 $\varepsilon$ 求 $h$ 导数为 $-1/2$，由 (7.2) 得一次往返转角 $\Delta\theta=\pi$，而不是 Kepler 轨道的 $2\pi$。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解答。** $b=\sqrt{9+7}=4$，半通径为 $b^2/\kappa=4$，由 $e^2=1+2\varepsilon b^2/\kappa^2$ 得 $e=1/2$。两个转向距离为 $4/(1+1/2)=8/3$ 与 $4/(1-1/2)=8$。一个径向周期转过 $2\pi(3/4)=3\pi/2$，相对一整圈少 $\pi/2$，近心方向后退。$3/4$ 已最简，四次径向往返内共转三整圈，首次闭合。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解答。** $b=h/2$，所以 $\Delta\theta=4\pi$、$\delta\varpi=2\pi$。方向只当作圆上的点读，则由于转了两整圈，近心时它与从前一样。可是这个相同的方向来自两圈而非一圈，$\Omega_\theta/\Omega_r=\Delta\theta/(2\pi)=2$，两频率不同。圆上的同一个方向不能记录中间走过了几圈。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解答。** 径向积分把 Kepler 的 $h$ 替成 $b$，由 (7.4) 得 $J_r=\kappa/\sqrt{-2\varepsilon}-b$。故
$$
\mathcal E=-\frac{\kappa^2}{2(J_r+b)^2},\qquad
\Omega_r=\frac{\kappa^2}{(J_r+b)^3},\qquad
\Omega_\theta=\frac{\kappa^2}{(J_r+b)^3}\frac hb,
$$
其中角向导数固定 $J_r,\alpha$，用 $\partial_h b=h/b$。从 $\Delta\theta=2\pi\Omega_\theta/\Omega_r$ 得 (8.2)。同一能量给出同一 $J_r+b$，径向频率相同；但 $h/b$ 仍可随 $h$ 变（$\alpha=0$ 时例外），所以同周期不意味着同转角。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解答。** $V'(\rho)=\lambda/\rho$，$V''(\rho)=-\lambda/\rho^2$。圆条件是 $h^2=\lambda\rho_0^2$，所以 $\rho_0=h/\sqrt\lambda$。角频率 $\omega_\theta=\sqrt\lambda/\rho_0$，径向频率的平方为 $2\lambda/\rho_0^2>0$。由 (8.3) 得小振动转角趋向 $2\pi/\sqrt2=\sqrt2\,\pi$。这不是任意偏心率下的值；大振幅会探到远离 $\rho_0$ 的区域，式 (8.3) 的二阶局部信息不足以决定整个往返积分。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解答。** 虽然此时不能定义正实数 $b$，有效势仍有意义：
$$
U_h'(\rho)=\frac{\kappa}{\rho^2}-\frac{h^2+\alpha}{\rho^3}>0 .
$$
因此同一有限能量在 $\rho>0$ 内至多遇见一个正转向点。没有一对不同转向点，就没有能反复从一端走到另一端的径向周期。定理 8.1 需要 $h^2+\alpha>0$ 形成一个有最低值的有效势阱；这项前提恰在该边界失效。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**解。** 由 $\mathbf r\times\mathbf v=(0,0,1)$，得 $\mathbf h=(0,0,1)$、$h=1$。能量 $E=(1/2)^2/2-1/2=-3/8$。再算 $\mathbf v\times\mathbf h=(1/2,0,0)$、$\mathbf n=(1,0,0)$，因此 $\mathbf e=(-1/2,0,0)$。当前 $\mathbf n$ 与 $\mathbf e$ 反向，对应 $\cos\nu=-1$；所以在远心点。半通径是 $1$，远心距离 $1/(1-1/2)=2$，近心距离 $1/(1+1/2)=2/3$。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**解。** 速度圆的半径为 $\kappa/h$，圆心到原点的距离为 $\kappa e/h$，且 $0<e<1$，所以原点在圆内。速度模是圆上点到原点的距离；完整绕行时最大与最小距离分别是 $(\kappa/h)(1+e)$、$(\kappa/h)(1-e)$。两者乘积是 $(\kappa/h)^2(1-e^2)$。由命题 9.1 的 $e^2=1+2Eh^2/\kappa^2$，化为 $-2E>0$。较大的速度发生在 $\mathbf n$ 与 $\mathbf e$ 同向的近心点。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**解。** 初始速度为零，守恒量 $h=0,E=-\kappa/r_0<0$。在任一个尚未碰撞的相连时间段上，$\mathbf r\times\mathbf v=0$，给 $\dot{\mathbf n}=0$，所以 $\mathbf n$ 固定；$\mathbf e=-\mathbf n$ 且 $e=1$。此轨道径向，半通径 $h^2/\kappa=0$，无法用 $\rho=h^2/\bigl(\kappa(1+e\cos\nu)\bigr)$ 做圆锥曲线分类。本例由负能量及纯径向加速度可见从初态往内落，而非一次通过后离去的非径向抛物线。命题 9.1 的模长等式在 $h=0$ 时不再用 $e$ 区分能量。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**解。** $1+2\cos\nu>0$ 的当前最大角区间可取 $(-2\pi/3,2\pi/3)$，两端半径都趋于无穷。令 $J(x,y)=(-y,x)$。在入射端 $\mathbf n\to(-1/2,-\sqrt3/2)$，速度圆公式给
$$
\mathbf v_{\rm in}=(\kappa/h)(\sqrt3/2,3/2).
$$
在离去端 $\mathbf n\to(-1/2,\sqrt3/2)$，得 $\mathbf v_{\rm out}=(\kappa/h)(-\sqrt3/2,3/2)$。两模均为 $\sqrt3\,\kappa/h$，点积为 $(3/2)(\kappa/h)^2$，除以模的乘积得夹角余弦 $1/2$。所以夹角为 $\pi/3$。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**解。** 在瞬时近心点 $\mathbf n=\mathbf e/e$，当前位置速度与 $\mathbf n$ 垂直（冻结的 Kepler 轨道在此半径取极小，而速度初值相同）。故命题 9.4 给 $\dot E=b\mathbf v\cdot\mathbf n=0$，且 $\dot{\mathbf h}=0$。同时 $\dot{\mathbf e}=-(bh/\kappa)J\mathbf n$，与 $\mathbf e$ 正交，所以 $\dot e=\mathbf e\cdot\dot{\mathbf e}/e=0$，但
$$
\frac{d}{dt}\left(\frac{\mathbf e}{e}\right)
=-\frac{bh}{\kappa e}J\mathbf n.
$$
若 $b\ne0$，这个变化非零。能量和偏心率模只记录尺度与形状，不记录长轴的朝向。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解。** 非零 $u$ 处，$\bar z=\bar u^2$、$\dot z=2u'/\bar u$，所以 $\operatorname{Im}(\bar z\dot z)=2\operatorname{Im}(\bar u u')$。后者对 $s$ 求导，结果是 $2\operatorname{Im}(|u'|^2+(E/2)|u|^2)=0$，因此在整个提升解上有定义且守恒。若更换全局平方根符号，则 $u,u'$ 同时变号，$u^2$ 和 $2u'/\bar u$ 均不变；因此不会改变物理解的速度与转向。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解。** $|z|=R$，故 $t(s)=Rs$。连续平方根得 $u(s)=\sqrt R\,e^{i\Omega R s/2}$，提升角频率 $\omega=\Omega R/2=\sqrt{\kappa/(4R)}$。圆轨道能量是 $E=R^2\Omega^2/2-\kappa/R=-\kappa/(2R)$，所以 $u''=-\omega^2u=(E/2)u$。而 $2|u'|^2-E|u|^2=2R\omega^2-ER=\kappa/2+\kappa/2=\kappa$。从提升角恢复物理角，要先把角度乘二，再把新时间导数除以 $R$，所以物理角频率是 $2\omega/R$，不是简单的两倍。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解。** $u''=0$ 和初值给 $u(s)=\sqrt{\kappa/2}\,s$，约束显然保持。取 $t(0)=0$，则 $t(s)=\kappa s^3/6$。而 $z(t(s))=(\kappa/2)s^2$，用实立方根消去 $s$ 获得
$$
z(t)=\left(\frac{9\kappa}{2}\right)^{1/3}|t|^{2/3}
$$
（沿正实轴）。非零时刻的速度模是 $(2/3)(9\kappa/2)^{1/3}|t|^{-1/3}$。进入和离开时速度方向相反，但都在同一射线上，且没有有限的零时刻速度。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解。** $u''=-u=(E/2)u$；$|u'|^2+|u|^2=(4\sin^2s+\cos^2s)+(4\cos^2s+\sin^2s)=5$，所以 $2|u'|^2-E|u|^2=10=\kappa$。由 $|u|^2=(5+3\cos 2s)/2$，积分得 $t(s)=5s/2+3\sin(2s)/4$。于是
$$
(s,t,z)=(0,0,4),\qquad
(\pi/2,5\pi/4,-1),\qquad
(\pi,5\pi/2,4).
$$
在所列三处中，第二处离力心最近，距离 $1$，另两处距离 $4$。$u(\pi)=-u(0)$ 已给同一物理状态，不用等到 $2\pi$。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解。** 令 $\lambda=\sqrt{E/2}>0$，则初值解是 $u(s)=\sqrt{\kappa/E}\sinh(\lambda s)$，其零点只有 $s=0$，且约束由初值 $|u'(0)|^2=\kappa/2$ 保证。因为 $|u(s)|^2$ 随 $s\to+\infty$ 指数增长，$t(s)=\int_0^s |u(r)|^2\,dr\to+\infty$。在正支，$\rho=z=u^2$，故 $d\rho/dt=2u'/u=2\lambda\coth(\lambda s)\to2\lambda=\sqrt{2E}$。这也可由非碰撞能量式检查：当距离趋无穷时，剩下的能量全是平动动能。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 题解。** $\Lambda=\sqrt{1\cdot4}=2$，$s=\sqrt{1-9/25}=4/5$，所以 $h=8/5,J_r=2/5$。式 (11.3) 给 $\dot\ell=1/8$、$\dot g=0$。而 $\dot\chi=(1/8)/(1-(3/5)\cos\chi)$，取决于 $\chi$，故偏近点角不是匀速角。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 题解。** 此处 $C=0,S=1,W=1,s=4/5$。式 (11.1) 给 $e^{if}=-3/5+(4/5)i$，故余弦为 $-3/5$，正弦为 $4/5$。定理 11.1 的角微分给 $\partial_\chi f=s/W=4/5$，固定 $e$；而 $\partial_e f=S/(sW)=5/4$，固定 $\chi$。这里的 $\partial_e$ 不是沿一条轨道求时间导数，因为轨道上 $e$ 是常量。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 题解。** $\chi=0$ 是近心点，$\chi=\pi$ 是远心点；式 (11.1) 给两处分别为 $\rho=a(1-e),a(1+e)$，因 $S=0$ 均有 $p_\rho=0$。近心点时 $2\Lambda e\sin\chi$ 的值为零，但固定 $\Lambda,e$ 的角导数是 $2\Lambda e\cos0=2\Lambda e$，不为零。全微分项可由外微分消掉，不是因为沿轨道每一点的导数都等于零。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 题解。** 代入 $\Lambda=J_r+h$，原角部分变为 $J_r\,d\ell+h\,d(\ell+g)$，故正则角分别是 $w_r=\ell$ 和 $w_\theta=\ell+g$。$H=-\kappa^2/[2(J_r+h)^2]$，对两个动量的导数都等于 $n=\kappa^2/(J_r+h)^3$，所以两角均以 $n$ 增长。瞬时极角的导数是 $h/\rho^2$，非圆椭圆上不恒定；它与这一个匀速角只共享每圈的总转角，不是同一个量。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 题解。** 固定三个量意味着沿 Kepler 动力流一圈。$\theta=g+f$ 与 $\ell$ 都增 $2\pi$，而 $g$ 固定；$2\Lambda e\sin\chi$ 回到初值。因此 (11.2) 积分给
$$
\oint p_\rho\,d\rho+2\pi h=2\pi\Lambda,\qquad
\oint p_\rho\,d\rho=2\pi(\Lambda-h).
$$
除以 $2\pi$ 正是第七章的径向作用量。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 题解。** $\Gamma=5-4=1$，故 $Q=0,P=\sqrt2$。$s=4/5$，$e=3/5$，近心方向沿正虚轴，所以 $(e_x,e_y)=(0,3/5)$；也可从 (12.3) 的因子 $\sqrt{(1+4/5)/10}=3/(5\sqrt2)$ 得到。最后 $\lambda=\ell+\pi/2$，按 $2\pi$ 取模。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 题解。** $\eta=0$ 满足方程，严格单调性给唯一的圆周解。对 (12.4) 隐微分得 $\partial_{e_x}\eta=\sin\eta/W$，$\partial_{e_y}\eta=-\cos\eta/W$；代入给 $0$ 与 $-1/(1-e_x)$。圆上 $e_x=e_y=0$ 且 $W=1$，两个偏导为零与负一，没有任何除以偏心率的操作。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 题解。** 从单调方程先知 $\eta-\lambda=O(|\xi|)$，在右边的正弦余弦代回 $\lambda$，得到
$$
\eta=\lambda+e_x\sin\lambda-e_y\cos\lambda+O(|\xi|^2).
$$
$s=\sqrt{1-|\xi|^2}=1+O(|\xi|^2)$，所以 $A_0=1+O(|\xi|^2)$、$B_0=O(|\xi|^2)$。因此
$$
\frac za=e^{i\lambda}+ie^{i\lambda}(e_x\sin\lambda-e_y\cos\lambda)-\xi+O(|\xi|^2)
=e^{i\lambda}+\frac{\bar\xi}{2}e^{2i\lambda}-\frac{3\xi}{2}+O(|\xi|^2).
$$
最后一步将正弦余弦拆为指数得到。这个展开在两个偏心率分量同时趋零的任何方向成立。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 题解。** $dQ=-\sqrt{2\Gamma}\sin g\,dg$，故 $P\,dQ=-2\Gamma\sin^2g\,dg$，一圈积分是 $-2\pi\Gamma$。由 $P\,dQ=-\Gamma\,dg+d(QP/2)$，全微分原函数一圈回到初值，故同样得到负号。此处沿的是 $g$ 增大的圈，不能把正面积未定向地代替一形式的环积分。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 题解。** $a=4,s=4/5$，由 (12.4) 得 $\eta=0,W=2/5$。又 $A_0=9/10,B_0=1/10,\xi=3/5$，所以 $z=4(1-3/5)=8/5$。速度为 $(1/8)/(2/5)\cdot 4i(9/10-1/10)=i$。从物理状态重算 $h=\operatorname{Im}(\bar z\dot z)=8/5$；能量是 $|\dot z|^2/2-1/|z|=1/2-5/8=-1/8$，故 $\Lambda=1/\sqrt{-2H}=2$，与输入一致。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 题解。** $s=4/5$，所以 $\langle\rho\rangle_t=4(1+9/50)=118/25$，$\langle1/\rho\rangle_t=1/4$。误将 $\chi$ 均匀平均时，后一个数是 $\frac14 I_1(1,3/5)=5/16$，偏大，因为少了近心段的时间权重 $W$。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 题解。** $\partial_A I_2=\bigl[(A^2-B^2)-3A^2\bigr]/(A^2-B^2)^{5/2}=-(2A^2+B^2)/(A^2-B^2)^{5/2}$。在积分内求导会给 $-2(A-B\cos\chi)^{-3}$，故三次分母的均值为 $(2A^2+B^2)/(2(A^2-B^2)^{5/2})$。取 $A=1,B=e$，由时间权重减去一次幂，最终得 $\langle\rho^{-4}\rangle_t=(2+e^2)/(2a^4s^5)$。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 题解。** 对时间平均，积分里有 $W$。于是 $\overline{\cos\chi\,W}=\overline{\cos\chi}-e\,\overline{\cos^2\chi}=-e/2$，这里横线是均匀 $\chi$ 的平均。$\overline{\sin\chi\,W}=0$，因为 $\sin\chi$ 与 $\sin\chi\cos\chi$ 的全周期积分都为零。代回 $\rho=a(1-e\cos\chi)$，得 $a(1+e^2/2)$。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 题解。** 由 $E=|\dot q|^2/2-\kappa/\rho=-\kappa/(2a)$，势能平均为 $-\kappa\langle1/\rho\rangle_t=-\kappa/a$。总能量不变，所以动能平均为 $-\kappa/(2a)+\kappa/a=\kappa/(2a)$。无需先知道沿轨道的速度分布。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 题解。** 固定 $\Lambda$ 与 $\kappa$ 时，两偏导分别为 $-\kappa^2/(\Lambda^3h^2)$ 和 $-3\kappa^3/(\Lambda^3h^4)$。若改固定 $e$，比例 $s=h/\Lambda$ 固定，改变 $h$ 就要同时改变 $\Lambda=h/s$；两个平均于是分别成为 $\kappa^2s^3h^{-4}$ 与 $\kappa^3s^3h^{-6}$，导数不同。这里不能把两种保持不变的曲线混用。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 题解。** $\bar R=\alpha\kappa^2/(2\Lambda^3h)$，所以固定 $\Lambda$ 时 $\partial_h\bar R=-\alpha\kappa^2/(2\Lambda^3h^2)$，代入得 $\Delta g=-\pi\varepsilon\alpha/h^2+O(\varepsilon^2)$。第八章的精确公式用的是势中的总系数，将那里的参数换成 $\varepsilon\alpha$，展开 $2\pi[(1+\varepsilon\alpha/h^2)^{-1/2}-1]$ 即是同一首项。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 题解。** $\bar R=-c\kappa/\Lambda^2$ 与 $h$ 无关，所以 (14.2) 的一阶项恰为零。整个势是 $-(\kappa+\varepsilon c)/\rho$；当 $\varepsilon$ 小且仍为吸引时，这仍是精确的 Kepler 模型，只更换引力参数。它的实际近心方向严格不动，故不产生高阶进动。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 题解。** 由平均半径 $a(1+e^2/2)$ 和 $e^2=1-h^2/\Lambda^2$，得到 $\bar R=c(3\Lambda^2-h^2)/(2\kappa)$。固定 $\Lambda$（也就是固定 $a$）与 $\kappa,c$，有 $\partial_h\bar R=-ch/\kappa$，所以 $\Delta g=-2\pi\varepsilon ch\Lambda_*^3/\kappa^3+O(\varepsilon^2)$。若把偏心率保持不变，就走在另一条作用量曲线上。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 题解。** 固定 $h$ 与初始能量，$\ell_0+2\pi$ 处的能量方程和 $\ell_0$ 的完全相同；$\partial_\Lambda H_\varepsilon>0$ 使根唯一，所以 $\Lambda$ 返回。$\rho,p_\rho$ 由 $(\Lambda,h,\ell)$ 的周期公式恢复，因而这两个径向量也返回。但极角还要加上 $g$；若这一圈的 $\Delta g$ 不是 $2\pi$ 的整数倍，位置方向就没有返回。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 题解。** 设 $\delta\Lambda=\Lambda(\ell)-\Lambda_*=O(\varepsilon)$。对能量等式作 Taylor 展开，得到 $n_*\delta\Lambda+\varepsilon[R(\Lambda_*,h,\ell)-R(\Lambda_*,h,0)]=O(\varepsilon^2)$。故
$$
\Lambda(\ell)=\Lambda_*+\frac{\varepsilon}{n_*}
 [R(\Lambda_*,h,0)-R(\Lambda_*,h,\ell)]+O(\varepsilon^2).
$$
对 $c/\rho$，在参考椭圆的 $\ell=0,\pi$ 处半径为 $a(1-e),a(1+e)$，故所求改变量的一阶项为 $2\varepsilon c e/(n_*a(1-e^2))$。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**习题 15.1 解。** $I(cq)=c^2I(q)$，$U(cq)=c^{-1}U(q)$。由 (15.1)，每项分子乘 $c$、分母乘 $c^3$，故 $\nabla_m U(cq)=c^{-2}\nabla_m U(q)=-c^{-3}\lambda(cq)$。所以新系数是 $\lambda/c^3$，这也与新的比值 $U(cq)/I(cq)$ 一致。缩放保留中心构型条件，但不会保留同一个时间尺度。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**习题 15.2 解。** 等质量使质心在中点。中间点从左右各受同样大小、方向相反的加速度，故为零。右端点由中点贡献 $-Gm/a^2$、由左端点贡献 $-Gm/(4a^2)$，合为 $-5Gm/(4a^2)$。左端点取相反号，故三处均满足加速度为 $-\lambda$ 乘位置，且 $\lambda=5Gm/(4a^3)$。这也表明非共线分类不排除共线中心构型。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**习题 15.3 解。** 将无序对变成有序对之和的一半，再展开平方：
$$
 \frac12\sum_{i,j}m_i m_j |q_i-q_j|^2
 =M\sum_i m_i|q_i|^2-\left|\sum_i m_i q_i\right|^2.
$$
质心为零使最后一项消失。写 $B=\sum_{i<j}m_i m_j$，等边构型满足 $\ell^2B=MI$，所以在 $I=1$ 时 $\ell=\sqrt{M/B}$，且由命题 15.3，
$$
 \lambda=\frac{GM}{\ell^3}=\frac{G B^{3/2}}{\sqrt M}.
$$
边长的归一化依赖各质量的两两乘积，而不是只依赖总质量。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**习题 15.4 解。** 取该顶点为 $(R,0)$，相邻点为 $(0,\pm R)$，距离均为 $\sqrt2 R$。两条相邻力的纵向分量抵消，横向加速度合为 $-Gm/(\sqrt2 R^2)$；对顶点在 $(-R,0)$，再给横向 $-Gm/(4R^2)$。于是
$$
 \lambda=\frac{Gm}{R^3}\left(\frac1{\sqrt2}+\frac14\right).
$$
旋转 $90^\circ$ 只轮换四个同质量点并旋转各自的加速度向量，所以其他三点得到同一个系数。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**习题 15.5 解。** 非空子水平集要求 $B>0$，因为所有引力项正。对任两个不同的点，
$$
 |q_i-q_j|\ge\frac{Gm_im_j}{B}\ge\frac{Gm_{\min}^2}{B}>0 .
$$
质心为零的 $I=1$ 球面在有限维空间紧；上述分离限制是这个球面里的闭条件，并让 $U$ 在其上保持连续。于是再加 $U\le B$ 后仍是紧集。关键是每对的单项都不超过总和：只能从一项或几项能够抵消的函数里得到总界时，不应照搬这个论证。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**习题 16.1 解。** 令 $\ddot r=0$，径向条件给 $r_0\dot\theta^2=\lambda/r_0^2$，故 $\dot\theta=\pm\sqrt{\lambda/r_0^3}$，符号指定旋转方向。共同周期为 $T=2\pi\sqrt{r_0^3/\lambda}$；总能量为
$$
 I_a e=I_a\left(\frac{r_0^2\dot\theta^2}{2}-\frac{\lambda}{r_0}\right)
      =-\frac{I_a\lambda}{2r_0}.
$$
位于质心的质点虽然固定，也不影响整幅构型的周期。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**习题 16.2 解。** 平面向量的有向面积率为 $\frac12(q_i\wedge\dot q_i)$，楔积指二维行列式。径向速度与位置平行而不贡献行列式，旋转保持行列式，故
$$
 \tfrac12(q_i\wedge\dot q_i)=\tfrac12 r^2\dot\theta\,(a_i\wedge Ja_i)
 =\tfrac12 |a_i|^2 h .
$$
每点的有向面积率乘 $2m_i$ 是其角动量；求和为 $h\sum_i m_i|a_i|^2=I_a h$。不同质点的面积率一般不同，但共同的归一化因子是 $h$。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**习题 16.3 解。** 式 (16.3) 给 $\dot r(0)=-\sqrt{2\lambda/r_0}$，其负号选择向内解。分离变量得到
$$
 t_c=\int_0^{r_0}\sqrt{s/(2\lambda)}\,ds
 =\frac{2r_0^{3/2}}{3\sqrt{2\lambda}}.
$$
由 (16.4) 的精确式 $r=C(t_c-t)^{2/3}$，其中 $C=(9\lambda/2)^{1/3}$，直接求导得 $\dot r=-(2C/3)(t_c-t)^{-1/3}$。位置仍收敛到零，径向速度却按三分之一次反幂增长。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**习题 16.4 解。** 将积分核写为
$$
 \frac{\sqrt{s}}{\sqrt{2\lambda}}\left(1+\frac{e}{\lambda}s\right)^{-1/2}
 =\frac{\sqrt{s}}{\sqrt{2\lambda}}
  \left(1-\frac{e}{2\lambda}s+O(s^2)\right).
$$
从零积至 $r$，得到
$$
 t_c-t=\frac{2r^{3/2}}{3\sqrt{2\lambda}}
          \left(1-\frac{3e}{10\lambda}r+O(r^2)\right).
$$
令 $R=(9\lambda/2)^{1/3}(t_c-t)^{2/3}$。取正的 $2/3$ 次方得到 $R=r(1-\frac{e}{5\lambda}r+O(r^2))$，于是
$$
 r=R+\frac{e}{5\lambda}R^2+O(R^3).
$$
首项不带能量，校正的符号才随 $e$ 改变。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**习题 16.5 解。** 新形状为 $a'=ca$，新尺度 $r'=r/c$，于是 $(r')R_\theta a'=q$ 没有变。运动的有效平面向量变为 $w'=w/c$，而习题 15.1 给 $\lambda'=\lambda/c^3$。因此
$$
 -\lambda'\frac{w'}{|w'|^3}
 =-\frac{\lambda}{c}\frac{w}{|w|^3}=\ddot w/c=\ddot w',
$$
正是同一运动的重标。由于 $I_{a'}=c^2I_a$、$h'=h/c^2$、$e'=e/c^2$，两个总量 $I_{a'}h'$ 与 $I_{a'}e'$ 分别等于原值。改变形状的取尺，不会改变物理轨道。

</div>


## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**习题 17.1 解。** 令 $L=x_2-x_1>0$，$M=m_1+m_2$。质心条件解得 $x_1=-m_2L/M,\ x_2=m_1L/M$。正向于第二点的第一点加速度为 $Gm_2/L^2$，而 $-\lambda x_1=\lambda m_2 L/M$；相等要求 $L^3=GM/\lambda$。第二点的加速度为 $-Gm_1/L^2$，用同一 $L$ 代入恰为 $-\lambda m_1L/M=-\lambda x_2$。因此该正根给两条方程同时成立的位置。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**习题 17.2 解。** 将原构型反射并交换两个等质量端点，得到仍在原顺序、并具有同样 $\lambda$ 的解。由唯一性，必有 $x_1=-x_3$、$x_2=-x_2=0$。因此质心即中点。代入 $(-a,0,a)$，中点受两端引力抵消；左端的向右加速度为
$$
\frac{GM}{a^2}+\frac{Gm}{(2a)^2},
$$
它应等于 $\lambda a$。由此 $\lambda=G(M+m/4)/a^3$，右端因对称满足同一方程。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**习题 17.3 解。** 记（17.3）的右边为 $P(s)$。按正文三份质量分别乘的式子，在 $s=1$ 得 $P(1)=7m_1-7m_3=-21$；在 $s=2$ 得
$$
P(2)=104m_1+63m_2-19m_3=208+189-95=302.
$$
连续性给区间内有根，命题 17.2 的唯一性说明这就是原间距比。将原构型整条反射，并按新顺序从左到右读出 $5,3,2$，原来的第二段成为第一段、第一段成为第二段，所以比值变成 $1/s$。反射保持中心构型方程，这个倒数就是新顺序的唯一正根。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**习题 17.4 解。** 原加速度的每项为 $G m_j(x_j-x_i)/|x_j-x_i|^3$。质量乘 $\gamma$、坐标乘 $a=\gamma^{1/3}$ 后，每项乘 $\gamma/a^2=a$，所以新加速度是原先的 $a$ 倍，正好仍为 $-\lambda(a x_i)$。正缩放不改排列，且 $\sum_i(\gamma m_i)(a x_i)=\gamma a\sum_i m_i x_i=0$。新数据下的唯一性表明没有第二个同顺序的构型。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**习题 17.5 解。** 四质量相等，变换 $(x_1,x_2,x_3,x_4)\mapsto(-x_4,-x_3,-x_2,-x_1)$ 保持质量、原顺序与系数 $\lambda$。按定理 17.1 它一定固定唯一构型，故两对位置互为相反数。若等间距，正缩放后可写成 $(-3/2,-1/2,1/2,3/2)$。左端的加速度除以 $Gm$ 为 $1+1/4+1/9=49/36$，第二点的左右近邻相消，只余向最右端的 $1/4$。因而两点为满足中心方程所需的 $\lambda/(Gm)$ 分别是 $49/54$ 与 $1/2$。它们不同，所以等间距形状不是中心构型。反射对称只决定哪对位置互相对应，不决定相邻间距全部相等。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**习题 18.1 解。** 对 $\tilde q$ 求两次导数会乘上 $a(a^{-3/2})^2=a^{-2}$，而力的负二次齐次性也给相同系数，所以牛顿方程不变。比较对应时刻 $\tilde t=a^{3/2} t$，有 $\tilde r=ar$、$\tilde s=s$、$d\tilde r/d\tilde t=a^{-1/2}\dot r$ 与 $d\tilde s/d\tilde t=a^{-3/2}\dot s$。由定义 $\tilde v=v,\ \tilde w=w$。另外
$$
d\tilde\tau=\frac{d\tilde t}{\tilde r^{3/2}}=\frac{dt}{r^{3/2}}=d\tau,
$$
所以新时间只可能差起点常数。绝对大小留在 $r$，没有留在 $(s,v,w)$ 或这把新时间尺里。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**习题 18.2 解。** 因 $\nabla_S U(s)=0$，$w=0,\ s=\mathrm{const}$ 的子系统保持不变。能量给 $v^2/2=U(s)-|\mathcal E|r$，所以 $r$ 至多为 $U(s)/|\mathcal E|$，在该值恰有 $v=0$。对保持同形的解，式（18.1）与能量式还给 $v'=\mathcal E r$，故在这个转折点 $v'=-U(s)<0$。越过转折点前一小段时间，$v>0$ 因而 $r'>0$；之后 $v<0$ 因而 $r'<0$。这说明到达最大尺度的解不是在该尺度静止，而是径向折返。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**习题 18.3 解。** 由 $\dot q=r^{-1/2}(v s+w)$，每项 $q_i\wedge\dot q_i=r^{1/2}s_i\wedge(vs_i+w_i)=r^{1/2}s_i\wedge w_i$，得所述角动量式。对边界前的原方程求导，$\dot q_i\wedge\dot q_i=0$，各对引力的力矩之和正比于 $(q_i-q_j)\wedge(q_j-q_i)=0$，因此 $\mathcal L$ 保存。若在 $r\to0$ 时形状离任何碰撞对有统一正下界，$U(s)$ 有界；有限能量与（18.2）使 $\|w\|_m$ 有界。各项 $s_i,w_i$ 也由质量范数控制，所以右端因 $r^{1/2}\to0$ 而趋零。守恒迫使 $\mathcal L$ 一开始就为零。这一步用了形状远离碰撞子集，以便由能量控制归一化速度。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**习题 18.4 解。** 非平衡轨迹的 $v$ 在每个非退化的时间段上严格增加，所以两端极限满足 $v_+>v_-$。当两端都向内，$v_\pm=-\sqrt{2U(s_\pm)}$，右端根号前为负号，故 $U(s_+)<U(s_-)$。两端都向外时，$v_\pm=+\sqrt{2U(s_\pm)}$，根号前为正，因此 $U(s_+)>U(s_-)$。如果首尾是不同号，就不能用这两种同号比较直接给出势值次序。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**习题 18.5 解。** 在给定排列、质心为零的直线内，第十七章给唯一的中心构型模正缩放；规定质量长度 $\|s\|_m=1$ 后，得到唯一的形状 $s_* $。前向轨迹的预紧性使至少有一个极限点，定理 18.2 使每个极限点只可能是 $(s_*,\pm\sqrt{2U(s_*)},0)$。而 $v$ 单调有界，只有一个极限值，故两个符号至多有一个能出现。若轨迹没有收敛到这个唯一可能的点，就会有一列充分晚的状态与该点保持正距离；紧性再取子列，将得到另一个极限点，矛盾。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

令 $b=\|h\|_m>0$，大圆 $s(t)=\cos(bt)s_*+\sin(bt)h/b$ 保持单位范数。其初速度为 $h$，初加速度为 $-b^2s_*$。普通链式法则给
$$
(U(s(t)))''\big|_{t=0}
=D^2U(s_*)[h,h]-b^2\langle\nabla_m U(s_*),s_*\rangle_m
=D^2U(s_*)[h,h]+b^2U(s_*),
$$
最后用中心构型的球面梯度为零与齐次微分关系 $\langle\nabla_m U,s_*\rangle_m=-U(s_*)$。另外每个整体旋转都是球面的等距变换且保 $U$，所以球面梯度在整条旋转平衡点曲线上为零；对这条零梯度曲线取协变导数得到 $\mathcal H(Js_*)=0$。这证明的是整个向量落在核内，不只是某个二次型取零。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

此时方程为 $\mu^2-2\mu-\kappa=0$。若 $\kappa=3$，根为 $3,-1$，一增一衰；若 $\kappa=-1$，多项式为 $(\mu-1)^2$，两根重合，形状坐标通解为 $(C_1+C_2\tau)e^\tau$，其速度由对 $\tau$ 求导得到；若 $\kappa=-2$，根为 $1\pm\mathrm i$，实解由 $e^\tau\cos\tau$ 和 $e^\tau\sin\tau$ 张成。后两种虽然 Hessian 均为负，却是反阻尼条件下的增长解。只有第三种呈真正的复指数。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

记这两个矩阵为 $A_1,A_2$。它们均无迹对称且平方为 $I_2$，故由 $\sum_i s_i s_i^{\mathsf T}=I_2/2$，每组位移的平方范数为 $\operatorname{tr}(A_j^{\mathsf T}A_j)/2=1$。交叉内积为 $\operatorname{tr}(A_1^{\mathsf T}A_2)/2=0$。在定理 19.1 的参数中，它们分别是 $(a,b)=(1,0),(0,1)$，所以两个 Hessian 二次型均为 $9/2$，混合项为零。两种几何方向并不同，但这份二次能量不区分它们。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

球面切空间的 Hessian 谱是 $0,9/2,9/2$，向内速度为 $-\sqrt6$。零模态按 (19.2) 给指数 $0,\sqrt6/2$（各一次），两份非零模态各给 $(\sqrt6+\sqrt{78})/4$ 与 $(\sqrt6-\sqrt{78})/4$，所以这两根各重复两次。合计六个线性指数：零一维，正三维，负二维。固定能量但允许尺度离开零时，(19.1) 仅增加 $\delta r'=v_*\delta r$ 的指数 $-\sqrt6$。$\delta v$ 由能量微分依附于 $\delta r$，不再算一个独立自由度。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

在零能同形轨迹中，$s=s_*$、$w=0$，向内分支有 $v=v_*<0$ 恒定。于是 $r(\tau)=C e^{v_*\tau}$，其中 $C>0$。换时关系给
$$
t_c-t(\tau)=\int_\tau^\infty C^{3/2}e^{(3v_*/2)u}\,du
=-\frac{2C^{3/2}}{3v_*}e^{(3v_*/2)\tau}.
$$
故 $e^{\mu\tau}$ 与 $(t_c-t)^{2\mu/(3v_*)}$ 只差与时间无关的非零因子（实正变量的幂用实对数定义）。当 $\operatorname{Re}\mu<0$ 时，幂的实部为正，因为 $v_*<0$，所以线性扰动趋零；增长指数则会给负幂。这只是沿同形背景的线性变量的换时。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

从 (20.1) 与 $\|Js\|_m=1$ 得 $\mathcal J^2\leq r\|w\|_m^2$。定能关系给 $\|w\|_m^2\leq2(U(s)+r\mathcal E)\leq2(M+|\mathcal E|)$，因为此时 $r\leq1$。因此
$$
r\geq\frac{\mathcal J^2}{2(M+|\mathcal E|)}>0 .
$$
正分母来自正的引力势上界 $M$。该下界对所述区域的轨迹成立；若形状接近内部碰撞使 $U(s)$ 不再有同一个有限上界，就不能用这一固定正数阻止 $r$ 变小。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

在两条相邻边上的位移差分别为 $\pm(3/\sqrt6)(c\,e_x+d\,e_y)$，外端之间则为零。由于原连线沿 $e_x$，(19.4) 的每条相邻边二次贡献是 $(3/2)(2c^2-d^2)/a^3$。加两条再加球面修正 $U(s_*)(c^2+d^2)$，结果是
$$
\langle h,\mathcal H h\rangle=\frac{29c^2-7d^2}{\sqrt2}.
$$
初始输入的纵横内积为零，原势二阶项的混合偏导也因平行与垂直分解消失，所以没有 $cd$ 项。非零且二次型为零时必有 $c\ne0$，而 $d/c=\pm\sqrt{29/7}$。这些斜向位移不在 Hessian 的核内：两个非零特征值相消只说二次型取零。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

$\ell(s,w)=\langle Js,w\rangle_m$ 的一阶变分为 $\langle J\xi,w_*\rangle_m+\langle Js_*,\eta\rangle_m$；因 $w_*=0$，只剩后项。因此限制 $\ell=0$ 等价于在线性速度中除去 $\eta$ 沿 $Js_*$ 的分量。旋转商则让相差整体转角的形状成为同一点，所以除去 $\xi$ 沿 $Js_*$ 的分量。前者是速度约束，后者是坐标等价，两个步骤独立。在旋转方向的二维块中，零指数是旋转位置自由，$-v_*/2$ 指数是旋转速度自由；只有两步都完成才不会把它们当成内部形状模式。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

约化的正三角形向内平衡点有两个非旋转 Hessian 正特征值，每个给一负一正，故稳定和不稳定实维数为 $(2,2)$。共线向内点的纵向模式给一个负根和一个正根，横向为实部正的复根对，故为 $(1,3)$；换成向外时复根实部负，纵向仍一正一负，得到 $(3,1)$。加入固定能量流形的额外尺度模式时，向内的 $v_*<0$ 增加一个稳定方向，向外的 $v_*>0$ 增加一个不稳定方向，所以三个计数分别变成 $(3,2),(2,3),(3,2)$。这些是线性谱的计数，非线性稳定流形的全局走向未由此决定。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

写 $v_*=-\sqrt{5\sqrt2}$，横向复指数有实部 $-v_*/4>0$ 与虚部绝对值 $\omega=\sqrt{51\sqrt2}/4$。由练习 19.5，$\tau=\frac{2}{3v_*}\log(t_c-t)+c$（常数 $c$ 与选择的时间起点有关）。故线性振幅的实幂指数为 $2(-v_*/4)/(3v_*)=-1/6$，而相位关于 $\log(t_c-t)$ 的频率绝对值为
$$
\frac{2\omega}{3|v_*|}
=\frac16\sqrt{\frac{51}{5}} .
$$
例如一份横向实解可写为 $A(t_c-t)^{-1/6}\cos[(\sqrt{51/5}/6)\log(t_c-t)+\phi]$，其中 $A,\phi$ 为常数。这一振幅在背景坍缩时反而增长，一旦超出小扰动范围，线性近似不再保证原方程的行为。因此它不能证明任意共线碰撞都会呈这种趋近振动，更不证明带非零横向初扰动的轨迹仍然走向同一碰撞点。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

代入 (21.2) 给 $(X,Y,Z)=(0,0,1)$，(21.3) 给 $d_{12}^2=2,d_{13}^2=d_{23}^2=1/2$。由逆变换三点分别为 $-1/\sqrt2,1/\sqrt2,0$，故标签三在中间，标签一、二为外端。势为 $1/\sqrt2+2\sqrt2=5/\sqrt2$，与先前共线中心构型的读数一致。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

$\bar\xi\eta=\pm\mathrm i/2$，而两坐标模长相同，故 $(X,Y,Z)=(0,\pm1,0)$。三平方边长都是一，势都是三；由 (21.4) 有向面积分别为 $\sqrt3/4,-\sqrt3/4$。整体平面旋转保持 $\bar\xi\eta$ 不变，也保持有向面积符号；两个形状因此不同。它们虽是镜像，镜像本身不在这里的允许相似变换内。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

若 $1+n_i\cdot p=0$ 且 $|p|\leq1$，Cauchy–Schwarz 取等强制 $p=-n_i$。按 $12,13,23$ 的顺序，三处盘面是
$$
(0,-1),\qquad(-\sqrt3/2,1/2),\qquad(\sqrt3/2,1/2).
$$
球面还原时 $Y=0$，故三像点在同一赤道上，彼此单位球内积为 $-1/2$。完整形状球距离为 $\tfrac12\arccos(-1/2)=\pi/3$。这些点在真正的无碰撞空间已删去，所给距离只是完整球面或其完备化的读数。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

利用 $(1+x)^{-1/2}=1-x/2+3x^2/8+O(x^3)$，令 $x=n_i\cdot p$ 再求和；线性项由三个 $n_i$ 之和为零抵消。二次项为
$$
\frac38\sum_i(n_i\cdot p)^2
=\frac38\cdot\frac32|p|^2=\frac9{16}|p|^2.
$$
故极点附近 $\Phi=3+\frac9{16}|p|^2+O(|p|^3)$，作为普通单位球坐标，其 Hessian 是 $9/8$ 倍恒等。若用质量度量的单位切坐标 $h$，则 $p=2h+o(|h|)$，二次项变为 $9|h|^2/4$，Hessian 对应系数为 $9/2$。注意 Hessian 有二次泰勒系数的二倍。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

两个极点在普通单位球上互为反点，角距离为 $\pi$，而形状距离是最优整体旋转的 $S^3$ 距离，由命题 21.1 必取一半，得到 $\pi/2$。任一赤道点与极点的单位球内积为零，角距离为 $\pi/2$，所以完整形状球距离为 $\pi/4$。直接使用普通单位球的角距离会恰好多计一倍，也不符合上一题检验的局部质量 Hessian 尺度。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

全局势最小值为三。$c=2.99$ 时没有任何形状；$c=3$ 时只有 $Y=\pm1$ 两个不同正三角形极点，各自为一个点。$c=3.1$ 时满足 $3<3.1<5/\sqrt2$，盘面低势区含原点附近、有内部且为凸闭盘，但还未触及赤道，所以 $\mathcal S_{3.1}$ 为分别围绕两个极点的两个互不相交闭盘。一个分支为点与一个分支为二维盘不能因连通分支计数相同就等同。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

$p=n_{13}$ 时，对应 $d_{13}^2=1+n_{13}\cdot n_{13}=2$，而 $d_{12}^2=d_{23}^2=1-1/2=1/2$。势为 $5/\sqrt2$，标签二处于中点。沿该半径 $\Phi(t n_{13})$ 在 $t>0$ 严格增，由 (21.6) 的正二阶导及原点一阶零导得到。当 $t$ 从一略减，形状球的 $Y$ 变成 $\pm\sqrt{1-t^2}$，既可进入上半球也可进入下半球，并且势减小。这不与赤道上该点是局部最小值矛盾，因为所用变形不再留在赤道。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

三方向内积为 $t,-t/2,-t/2$，所以
$$
\Phi(t n_{12})=(1+t)^{-1/2}+2(1-t/2)^{-1/2},
\qquad
\frac{d\Phi}{dt}=\frac12\left[(1-t/2)^{-3/2}-(1+t)^{-3/2}\right].
$$
当 $0<t\leq1$，括号正，故函数严格增，终值为 $5/\sqrt2$。朝反方向，三个长度平方为 $1-t,1+t/2,1+t/2$，在 $t\uparrow1$ 时第一项趋零，势趋无穷。也就是同一条过原点的直径两端一端为 Euler 门槛，另一端为二体碰撞，两者不应混淆。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

每份闭盘 Euler 数均为一。$c=c_E$ 时两份盘的交由三个孤立点组成，Euler 数为三；故并集为 $1+1-3=-1$。当 $c>c_E$，交集为三条闭弧，各自收缩到一点，仍有 Euler 数三，计算得相同的 $-1$。然而在首个值中，三个粘点各有附近去心区域分成两片的局部模型，不可能同胚于一个普通实二维开盘或闭半盘（这些去心邻域连通）。第二个值的弧内和弧端粘合则分别产生普通内点和边界点。Euler 数记录粗略拓扑总量，不能自动排除局部奇点。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

由 (18.2) 得 $v^2+\|w\|_m^2=2(U-r)$，所以在给定尺度，允许形状满足 $U\geq r$。当 $r=2<3$，除三个碰撞点以外全部球面允许，连通。$r=3.2$ 介于两个门槛之间，去掉围绕正、反取向极点的两份开低势盘；球面剩下一个两边界圆的连通区域，再删三个碰撞点后仍连通。$r=4>5/\sqrt2$，低势区为一个三边界曲面，补侧的高势区由三个闭盘构成，三盘各去掉其内的碰撞点，故有三个互不相接分支。低势集合在中间阶段反而有两个分支、在最后阶段则是一个分支，所以不能将它的分支数直接当作运动可能形状的分支数。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

正三角形的势为 $U=3$，$e=1$、$\mathcal J^2=1$。二次式为 $r^2-3r+1/2$，两根
$$
r_-=\frac{3-\sqrt7}2,\qquad r_+=\frac{3+\sqrt7}2,\qquad
r_-r_+=\frac12.
$$
在根处总能量恰等于修正势。由 (23.1) 的能量分解，剩余动能 $\frac12\dot r^2+\frac{r^2}{2}\|\dot s_h\|_m^2$ 必为零，两项又都非负，故径向和内部形状速度都须零。此刻可有整体转动；整条轨迹是否保持该尺度则还需动力学条件。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

允许形状满足 $U\geq\sqrt2|\mathcal J|$。当 $|\mathcal J|=2$，门槛 $2\sqrt2<3$，整个无碰撞形状球允许，连通。第二种门槛为 $12\sqrt2/5$，平方 $288/25$ 落在 $9$ 与 $25/2$ 之间，故排除两个不相交低势盘的内部，高势区域还保持一个连通分支（碰撞点仍删去）。第三种门槛 $3\sqrt2$ 的平方 $18>25/2$，超过三个 Euler 门槛，允许形状被划为三个相互隔离的区域。两次跨过的地形势阈值相同，这里改变的是角动量造成的能量门槛。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

由 (23.5) 将分母提出 $U$：
$$
r_-=\frac{\mathcal J^2}{U[1+\sqrt{1-2e\mathcal J^2/U^2}]}
\sim \frac{\mathcal J^2}{2U}.
$$
所以当形状越来越接近内部碰撞，势无界，下根可以任意接近零。若势保持有界才有第二十章的正尺度下界。这个允许位置计算不足以排除形状退化与尺度缩小同时发生的动力学轨迹；要证明更一般的总碰撞约束，还需要针对引力奇点的具体动力学估计。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

正三角形的 $U_*=3$；代入 (23.6) 得 $r_*=4/3$、$\omega_*=2/(4/3)^2=9/8$、$\mathcal E_*=-9/8$。等间距共线形状的势为 $5/\sqrt2$，于是
$$
r_*=\frac{4\sqrt2}{5},\qquad
\omega_*=\frac{2}{32/25}=\frac{25}{16},\qquad
\mathcal E_*=-\frac{25/2}{8}=-\frac{25}{16}.
$$
两个角动量相同，角速度不同；因为需要维持相对平衡的尺度取决于形状的势。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

在径向平衡点，$V_{\mathcal J,rr}=3\mathcal J^2/r_*^4-2U_*/r_*^3=\mathcal J^2/r_*^4$，因此尺度方向一维为正。形状部分是 $-\mathcal H/r_*$；正三角形的两个形状 Hessian 特征值都为 $9/2$，所以修正势形状部分两维均为负，合计一正两负。共线形状的两个特征值为 $29/\sqrt2,-7/\sqrt2$，修正势使两者符号反转，合计二正一负。交叉块与 $\nabla_S U$ 成正比，在中心构型处为零。以上是修正势的静态二次型，完整方程还有下一章的线性速度联络项，不能直接套只含势的稳定判据。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

$A_N=\frac12(1-\cos\theta)d\phi$。在零角动量时，净角为 $-\int A_N$，故所给圈产生
$$
\Delta\Psi\equiv -\pi(1-\sqrt2/2)\pmod{2\pi}.
$$
北极帽面积由 $\int_0^{2\pi}\int_0^{\pi/4}\sin t\,dt\,d\phi$ 算出为 $2\pi(1-\sqrt2/2)$，其负一半正好给同一读数。此圆的 $Z=\sqrt2/2$ 不是三个碰撞点的 $Z$ 坐标，故整个运动学回路避开删点。它不要求是某个力学初值的解。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

此时 $\cos\theta=-\sqrt3/2$。北侧读数为 $-\pi(1+\sqrt3/2)$，而南侧因为 $A_S=-\tfrac12(1+\cos\theta)d\phi$，给 $+\pi(1-\sqrt3/2)$。后者减前者恰为 $2\pi$，所以两读数表示同一个物理净转角。南、北图的相位差为 $\phi$；沿一整圈方位角增加 $2\pi$，正是两局部角值差的来源。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

由 (24.5)，动态项是 $\mathcal J T/r_0^2$，几何项是 $-\Omega/2$，所以
$$
\Delta\Psi\equiv\mathcal J T/r_0^2-\Omega/2\pmod{2\pi}.
$$
几何项由形状回路的一形式积分得到；只要保留回路方向与走行次数，改变参数化速度并不改变这个线积分或有向球面面积。动态项则一般随耗时改变。零角动量是两项中特别简单的一种情况，并不意味着回路本身没有转动效果。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

把 (24.6) 写成 $\mathcal R=T_{\rm sh}-V_{\mathcal J}+\mathcal J A(\dot x)$，其中 $T_{\rm sh}=\dot r^2/2+(r^2/8)(\dot\theta^2+\sin^2\theta\dot\phi^2)$ 对速度是二次齐次，而 $A(\dot x)$ 是一次齐次。Euler 齐次公式给速度与导数之和为 $2T_{\rm sh}+\mathcal J A(\dot x)$。相减后得到守恒能量
$$
E_{\mathcal R}=\frac12\dot r^2+\frac{r^2}{8}(\dot\theta^2+\sin^2\theta\,\dot\phi^2)
+\frac{\mathcal J^2}{2r^2}-\frac{U}{r}.
$$
一次项完全消掉，结果与 (23.1) 的原力学能量相符，并且不依赖使用的局部联络图。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

北侧线性项为 $\mathcal J a(\theta)\dot\phi$，其中 $a(\theta)=(1-\cos\theta)/2$。按 Euler–Lagrange 方程，将该项贡献移到不含它的动力学方程右侧，$\theta$ 方向因位置偏导增加 $\mathcal J a'(\theta)\dot\phi$，$\phi$ 方向因动量时间导数增加而在右侧为 $-\mathcal J a'(\theta)\dot\theta$。两份附加力即
$$
(f_\theta,f_\phi)=\frac{\mathcal J}2\sin\theta\,(\dot\phi,-\dot\theta).
$$
累加瞬时功率 $f_\theta\dot\theta+f_\phi\dot\phi=0$。这说明联络速度项可以改变形状加速度方向，却不直接改变总能量；仅用修正势判断完整线性稳定时忽略的，正是这种力。

</div>
