# 第八章　能量和动量为什么必须一起换坐标

站台上看一件东西在运动，跟着它跑的人却可以把它看成静止。那么两个观察者对于动量的分歧，能不能和他们对能量的分歧用同一个公式解决？第七章已经用四向量把光的频率和传播方向绑在一起。本章对有质量的粒子也做同样的事，不过这次从它自己携带的钟出发。算完以后还可以核对：追过粒子时，动量的方向会翻转，但质量和能量的正号不会随之改变。

## 8.1 先用自己的钟给速度定尺度

沿用第六章的符号：$X=(ct,\mathbf x)$，$g(U,V)=U^0V^0-\mathbf U\cdot\mathbf V$，时间项为正。有质量粒子的世界线取类时且指向未来，世界线参数 $\tau$ 是固有时。无量纲切向量
$$
U=\frac1c\frac{dX}{d\tau}=\gamma(1,\boldsymbol\beta),
\qquad \boldsymbol\beta=\frac{\mathbf v}{c},\qquad
\gamma=(1-|\boldsymbol\beta|^2)^{-1/2}
$$
满足 $g(U,U)=1$，其中 $\mathbf v=d\mathbf x/dt$。第二个等号来自 $d\tau=dt/\gamma$。

**定义 8.1（四动量与能量）。** 对不变质量 $m>0$ 的粒子，取四动量 $P=mcU$。在给定惯性系写成
$$
P=(E/c,\mathbf p),\qquad
E=\gamma mc^2,\qquad \mathbf p=\gamma m\mathbf v. \tag{8.1}
$$
$E$ 是总能量；减去静止能量 $mc^2$ 后得到动能。对于无质量粒子，本章另用任意非零未来类光向量 $P$ 作四动量；它不能由固有时归一化。若描述频率为 $\omega$ 的光子，可用物理输入 $P=\hbar K$，其中 $K$ 是定义 7.1 的光波四向量。比例常数 $\hbar$ 不是从 Lorentz 几何推出的。

**命题 8.2（质量壳与变换）。** 不变质量 $m\ge0$ 的非零四动量满足
$$
E>0,\qquad E^2-c^2|\mathbf p|^2=m^2c^4. \tag{8.2}
$$
若新系沿固定有向轴以 $bc$ 运动，其中 $-1<b<1$、$\gamma_b=(1-b^2)^{-1/2}$，则
$$
E'=\gamma_b(E-bc p_\parallel),\qquad
p_\parallel'=\gamma_b(p_\parallel-bE/c),\qquad
\mathbf p_\perp'=\mathbf p_\perp. \tag{8.3}
$$
对于 $m>0$，可从任一系的动量读出 $\mathbf v=c^2\mathbf p/E$；对于 $m=0$，则有 $E=c|\mathbf p|$，并不存在让 $\mathbf p$ 变成零的惯性系。

**证明。** 对 $m>0$，$g(P,P)=m^2c^2 g(U,U)=m^2c^2$，改写即得（8.2）；对 $m=0$ 则直接用类光条件。两种四动量都指向未来，故 $E>0$。将式（6.1）作用到 $(E/c,\mathbf p)$ 得（8.3），由 $g$ 的不变与未来方向保持，式（8.2）在任一系成立。把式（8.1）的动量除以能量即得速度关系。若无质量粒子在某系有 $\mathbf p=0$，（8.2）也迫使 $E=0$，与非零性和 Lorentz 变换可逆矛盾。

反过来，给 $m>0$ 及任意 $\mathbf p$，选择（8.2）的正能量根后，$c^2\mathbf p/E$ 的模小于 $c$，从这个速度确可恢复（8.1）。在低速区间，展开 $\gamma=(1-|\mathbf v|^2/c^2)^{-1/2}$ 得
$$
E-mc^2=\frac{m|\mathbf v|^2}{2}+O\!\left(\frac{m|\mathbf v|^4}{c^2}\right).
$$
所以与经典动能比较的量是扣掉 $mc^2$ 的总能量，不是把整个 $E$ 近似成动能。

## 8.2 观察者读的是向自己的时间方向投影

**命题 8.3（观察者的能量读数）。** 设 $W$ 是惯性观察者的未来单位类时向量。它测得的能量和四向量形式的空间动量分别是
$$
E_W=c\,g(P,W),\qquad P_{\perp,W}=P-g(P,W)W. \tag{8.4}
$$
其中 $g(P_{\perp,W},W)=0$，空间动量的模是 $\sqrt{-g(P_{\perp,W},P_{\perp,W})}$。对 $m>0$，$E_W\ge mc^2$，且等号当且仅当 $W=P/(mc)$。对非零未来类光 $P$，每个这样的观察者都测到正能量，但能量可以任意接近零。

**证明。** 换到该观察者的静止系以后，$W=(1,\mathbf0)$，此时 $g(P,W)=E_W/c$，余下的 $P_{\perp,W}$ 正是时间分量为零的动量。两式只用 $g$ 与四向量，故坐标无关；模的公式也在该静止系直接成立。由（8.2），有质量的情形 $E_W=mc^2$ 恰当空间动量为零，即 $P=(E_W/c)W=mcW$。这是唯一的观察者时间方向，空间坐标轴仍可以旋转。

对类光 $P=(E/c)(1,\mathbf n)$，在旧系中取沿 $\mathbf n$ 运动的观察者 $W=\gamma_b(1,b\mathbf n)$，则 $E_W=\gamma_b(1-b)E=E\sqrt{(1-b)/(1+b)}$；当 $b\uparrow1$ 该值趋于零。对每个实际惯性观察者，它仍严格为正，因为在它的静止系，未来类光向量的时间分量为正。

**例题 8.4（从前进变成后退，能量没有变负）。** 粒子原来沿正轴以 $3c/5$ 运动，新系以 $4c/5$ 沿同轴运动。原来 $E/(mc^2)=5/4$、$p_\parallel/(mc)=3/4$。式（8.3）给出 $E'/(mc^2)=13/12$、$p_\parallel'/(mc)=-5/12$，所以它在新系的速度是 $-5c/13$。方向反过来了，但 $13^2-5^2=12^2$，且时间分量仍正。

## 8.3 一次加速同时改变能量和空间动量

**命题 8.5（定质量粒子的功率恒等式）。** 设上述有质量粒子保持 $m$ 不变，且 $P$ 随固有时可微。定义四力 $\mathcal F=dP/d\tau$、坐标三力 $\mathbf f=d\mathbf p/dt$。则
$$
g(P,\mathcal F)=0,\qquad
\frac{dE}{dt}=\mathbf f\cdot\mathbf v,\qquad
\mathcal F=\gamma\big(\mathbf f\cdot\mathbf v/c,\mathbf f\big). \tag{8.5}
$$

**证明。** 对 $g(P,P)=m^2c^2$ 按 $\tau$ 求导得第一式。另按坐标时间对（8.2）求导，得到 $E\,dE/dt=c^2\mathbf p\cdot\mathbf f$。$E>0$，而 $c^2\mathbf p/E=\mathbf v$，于是得到第二式。最后因 $dt/d\tau=\gamma$，直接微分 $P=(E/c,\mathbf p)$ 得第三式。若允许静质量变化，第一个右侧仍为零的依据就不再成立。

## 延伸阅读

四速度、四动量与观察者所测分量可与 [Scott Hughes 的 MIT 8.033 相对论讲义](https://ocw.mit.edu/courses/8-033-introduction-to-relativity-and-spacetime-physics-fall-2024/mit8_033_f24_lec_full.pdf#page=54) 第七讲对照；计算时要先对齐度量符号及单位。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**8.1** 质量为 $m>0$ 的粒子沿正轴以 $3c/5$ 运动。算 $E,\mathbf p$ 的轴向分量和动能，用（8.2）核对质量，再换到以同一速度运动的新系。

</div>

<div data-mb-exercise="ch08-ex02">

**8.2** 在旧系中一个有质量粒子的 $E=5mc^2/3$，动量沿轴的负向。求其旧系速度；若新系沿轴的正向以 $3c/5$ 运动，求 $E',p_\parallel'$ 与新速度。

</div>

<div data-mb-exercise="ch08-ex03">

**8.3** 在二维空间的旧系中有一个光子，能量 $E$、方向 $(0,1)$。新系沿第一轴以 $3c/5$ 运动。用四动量求新系的能量和方向，并用式（8.2）核对。

</div>

<div data-mb-exercise="ch08-ex04">

**8.4** 质量 $m>0$ 的粒子从静止起，在一维坐标系里满足恒定的坐标三力 $f>0$。求 $p(t),E(t),v(t)$（$t\ge0$），并计算到时间 $t$ 时三力所做的功。

</div>

<div data-mb-exercise="ch08-ex05">

**8.5** 在一维中写粒子的 $P=mc(\cosh\eta,\sinh\eta)$ 和观察者的 $W=(\cosh\zeta,\sinh\zeta)$。先用（8.4）求能量，再确定观察者所测的有符号空间动量，检验在哪种情形能量最小。

</div>
