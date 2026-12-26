# 习题解答

## 第一章

<div data-mb-solution="inertial-frame-01-coordinate-answer" data-mb-for="inertial-frame-01-coordinate">

**1.1** $x-a=(2,6)+t(-3,1)$。$J^{\mathsf T}(u,v)=(v,-u)$，故
$$
q=(6,-2)+t(1,3), \qquad \dot q=(1,3).
$$
新系速度不是旧系速度与原点速度之差直接做分量比较；差向量还要经过 $J^{\mathsf T}$ 转到新轴。

</div>

<div data-mb-solution="inertial-frame-01-compose-answer" data-mb-for="inertial-frame-01-compose">

**1.2** 常数相加得到 $(1,0)+J(2,1)=(0,2)$，线性时间项的系数为 $(1,2)+J(0,1)=(0,2)$。旋转项为 $-Jy$。故 $x=(0,2)+t(0,2)-Jy$。因为 $J(-J)=I_2$，逆变换是 $y=J(x-(0,2)-t(0,2))$；展开也可写成 $y=Jx+(2,0)+t(2,0)$。

</div>

<div data-mb-solution="inertial-frame-01-accelerating-answer" data-mb-for="inertial-frame-01-accelerating">

**1.3** $q=x-a=(t-t^2,-2t^2)$，故 $\ddot q=(-2,-4)$ 米每平方秒。原轨迹加速度为零而新轨迹的加速度不为零，所以至少有一条自由轨迹未被保留，已足以否定惯性参考系的判据。

</div>

<div data-mb-solution="inertial-frame-01-local-tests-answer" data-mb-for="inertial-frame-01-local-tests">

**1.4** 令 $S=R^{\mathsf T}$。在 $t_0$ 各轨迹的位置相同、原加速度均零。以第一条的 $\ddot q$ 为基准相减，得到 $\dot S(t_0)$ 把两个线性无关的速度差送到零，所以 $\dot S(t_0)=0$，即 $\dot R(t_0)=0$。但原点加速度不能由此单独得出。余下的方程为 $S(t_0)\ddot a(t_0)=\ddot S(t_0)(x(t_0)-a(t_0))$；在单一时刻零一阶导不推出零二阶导。例如取 $t_0=0$，相交位置为 $(1,0)$，令 $R$ 的转角为 $\alpha t^2/2$，令 $a(t)=(0,-\alpha t^2/2)$。于是 $S(0)=I_2$、$\dot S(0)=0$、$\ddot S(0)=-\alpha J$。任一从 $(1,0)$ 出发的自由轨迹在 $0$ 时都有 $\ddot q(0)=0$，而 $\ddot a(0)=(0,-\alpha)$ 随 $\alpha$ 而变。若相交位置又恰好是坐标原点，前式的右边才因位置差为零而直接迫使 $\ddot a(t_0)=0$。

</div>

<div data-mb-solution="inertial-frame-01-common-acceleration-answer" data-mb-for="inertial-frame-01-common-acceleration">

**1.5** 取 $a(t)=\tfrac12t^2g$、$R=I_2$，则 $q_i(t)=b_i+t u_i$，均是匀速直线，包括可能静止的情形。任意 $i,j$ 的相对向量为 $b_i-b_j+t(u_i-u_j)$，共同的 $g$ 消去。因此改变 $g$ 而不改初始相对数据，不改变所列全部相对轨迹。

</div>

## 第二章

<div data-mb-solution="inertial-frame-02-free-acceleration-answer" data-mb-for="inertial-frame-02-free-acceleration">

**2.1** $J\dot q=(-1,0)$，所以科里奥利加速度为 $-2\omega J\dot q=(4,0)$。离心加速度 $\omega^2q=(4,0)$。原点固定、外力为零且角速度恒定，另外几项都为零，合得 $\ddot q=(8,0)$ 米每平方秒。

</div>

<div data-mb-solution="inertial-frame-02-moving-origin-answer" data-mb-for="inertial-frame-02-moving-origin">

**2.2** $R=J$ 不变，故 $\omega=\dot\omega=0$。只剩 $-R^{\mathsf T}\ddot a=-J^{\mathsf T}(2,3)=(-3,2)$。$(-2,-3)$ 是在原轴上表示的相对加速度；此题要求把它换到新轴上。

</div>

<div data-mb-solution="inertial-frame-02-energy-balance-answer" data-mb-for="inertial-frame-02-energy-balance">

**2.3** $E_{\mathrm{rot}}=(2/2)\cdot4-(2/2)\cdot1=3$ 焦耳。原坐标速度由 $R(\dot q+\omega Jq)=R(0,3)$ 给出，所以动能是 $9$ 焦耳。角动量 $L=2(1,0)\times(0,3)=6$ 千克·平方米每秒，故 $E_{\mathrm{lab}}-\omega L=9-6=3$ 焦耳。

</div>

<div data-mb-solution="inertial-frame-02-quartic-stationary-answer" data-mb-for="inertial-frame-02-quartic-stationary">

**2.4** 常位置 $q_0$ 的速度和加速度都为零。梯度为 $(k+\lambda\|q_0\|^2)q_0$，因此平衡式是 $(m\omega^2-k-\lambda\|q_0\|^2)q_0=0$。非零解存在当且仅当 $m\omega^2>k$，所有这类点落在半径 $\sqrt{(m\omega^2-k)/\lambda}$ 的圆上。原点总是解；当 $m\omega^2=k$ 时没有额外非零解。

</div>

<div data-mb-solution="inertial-frame-02-variable-angular-answer" data-mb-for="inertial-frame-02-variable-angular">

**2.5** 此时 $(Jq)\cdot\dot q=2$、$\|q\|^2=1$。故能量变化率为 $-1\cdot3\cdot2-1\cdot1\cdot3\cdot1=-9$ 瓦。原坐标中 $F=0$，由牛顿方程 $\ddot x=0$，速度不变，故其动能没有损失。变化的是角速度不恒定的坐标所定义的有效能量，不是原物理动能。

</div>
