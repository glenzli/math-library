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
