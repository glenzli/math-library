# 第一百六十五章 球形向量 Play–Stop 的圆周加载、稳定旋转响应与循环耗散

上一章研究球形屈服集的直线加载轨道。本章考察二维圆周加载的长期响应，证明屈服半径是弹性与塑性周期响应的临界输入半径。超临界时存在唯一持续塑性旋转的周期响应，并由球形法锥的几何性质建立任意初值的指数吸引估计。

## 165.1 圆周输入与球形法锥

在平面 $\mathbb R^2$ 中，令屈服集为 $a\overline B$，$a>0$。输入

$$
r(t)=R(\cos t,\sin t),\quad R\ge0,\qquad t\ge0 .
$$

其中 $t$ 为转角参数，周期 $2\pi$；采用恒定正角速度的时间重参数化不改变一圈的路径与耗散。记 $Q(t)$ 为旋转矩阵、$J=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$，于是 $Q'=QJ$, $r=RQ(t)e_1$、$r'=RQ(t)e_2$。由第163章，play 状态 $u$、stop 状态 $v=r-u$ 满足

$$
v(t)\in a\overline B\quad(\forall t\ge0),\qquad u'=r'-v'\in N_{a\overline B}(v)\quad\text{a.e.}
$$

几乎处处成立，每个可行初值均对应唯一绝对连续解。若 $u'\ne0$，由第164章球形法锥的公式得 $\|v\|=a$ 且 $u'=(\|u'\|/a)v$。若 $u'=0$，取非负倍数系数为 $\lambda=0$，于是总有

$$
u'=\lambda v,\quad\lambda= \|u'\|/a\ge0,\qquad
\lambda>0\ \Longrightarrow\ \|v\|=a
$$

几乎处处成立。

采用共转坐标表示 stop 状态 $w(t)=Q(-t)v(t)$，求导得到

$$
w'=R e_2-Jw-\lambda w,\qquad \|w\|\le a .
$$

共转坐标中的常向量 $w$ 对应原坐标中以相同角速度旋转的 stop 状态。反之，若 $w$ 绝对连续并满足上述自治方程及约束 $\|w\|\le a$、$\lambda\ge0$、$\lambda>0\Rightarrow\|w\|=a$（导数及系数条件几乎处处），则 $v(t)=Q(t)w(t)$ 满足球约束，并由求导得 $r'-v'=\lambda v\in N_{a\overline B}(v)$。故该共转表述与原包含式等价，求常解可归结为代数方程。

## 165.2 超临界圆周加载的精确周期解

假设 $R>a$。求边界常解 $w_p$、常数 $\lambda>0$ 满足

$$
(\lambda I+J)w_p=R e_2,\qquad\|w_p\|=a .
$$

由于 $J^\mathsf T=-J$、$J^2=-I$，有 $(\lambda I+J)^\mathsf T(\lambda I+J)=(\lambda^2+1)I$。取范数平方得 $R^2=(1+\lambda^2)a^2$，故唯一正系数 $\lambda$ 为

$$
\lambda_p=\sqrt{(R/a)^2-1}.
$$

利用 $(\lambda_p I+J)^{-1}=(\lambda_p I-J)/(1+\lambda_p^2)$，得

$$
\boxed{w_p=\frac{a^2}{R}(e_1+\lambda_p e_2),\qquad
v_p(t)=Q(t)w_p,\quad u_p(t)=r(t)-v_p(t).}
$$

直接计算得 $\|w_p\|=a$，且由代数方程有 $R e_2-Jw_p=\lambda_p w_p$。因此

$$
u_p'(t)=Q(t)(R e_2-Jw_p)=\lambda_p v_p(t)\in N_{a\overline B}(v_p(t)).
$$

初值合法、两条路径光滑且周期 $2\pi$，由解的唯一性这确是一条真实响应。其 stop 方向相对于输入径向沿旋转正方向超前 $\arctan\lambda_p$，而 play 向量在共转坐标系中的分量为 $R e_1-w_p=(a^2/R)(\lambda_p^2 e_1-\lambda_p e_2)$，故 play 方向相对输入径向滞后 $\arctan(1/\lambda_p)$。play 状态的旋转半径为

$$
\|u_p(t)\|=\|R e_1-w_p\|=\sqrt{R^2+a^2-2R(a^2/R)}=\sqrt{R^2-a^2}.
$$

超临界周期响应的 play 轨道为圆周，并在全周期内持续发生塑性运动。

![圆周周期解的相位与正交分解](assets/ch165-vector-play-circular-phase.svg)

图165.1　取 $a=3$、$R=5$，在输入为 $(5,0)$ 的时刻，周期响应满足 $r=u+v$，且 $u$ 与 $v$ 正交；stop 超前，play 滞后。

## 165.3 周期响应的全局指数吸引估计

设 $v$ 是同一输入下任意可行初值对应的 stop 解，$u=r-v$。以下与上一节周期解比较。由输入相同，$v'-v_p'=-(u'-u_p')$；又 $u'\in N_{a\overline B}(v)$ 且 $v_p\in a\overline B$，有 $\langle v-v_p,u'\rangle\ge0$。再利用 $u_p'=\lambda_p v_p$，

$$
\begin{aligned}
\frac12\frac d{dt}\|v-v_p\|^2
&=-\langle v-v_p,u'\rangle+\lambda_p\langle v-v_p,v_p\rangle\\
&\le-\lambda_p(a^2-\langle v,v_p\rangle).
\end{aligned}
$$

又 $\|v_p\|=a,\|v\|\le a$，故

$$
2(a^2-\langle v,v_p\rangle)
=\|v-v_p\|^2+a^2-\|v\|^2\ge\|v-v_p\|^2 .
$$

从上述两式得到 $\frac d{dt}\|v-v_p\|^2\le-\lambda_p\|v-v_p\|^2$ 几乎处处成立。平方距离在每个有限时间区间绝对连续，故乘积分因子 $e^{\lambda_p t}$ 得其加权平方距离的导数非正，积分至任意 $t\ge0$ 并开平方，得到

$$
\boxed{\|v(t)-v_p(t)\|\le e^{-\lambda_p t/2}\|v(0)-v_p(0)\|.}
$$

上述估计对 play 状态亦成立，因为 $u-u_p=-(v-v_p)$。上述指数吸引估计适用于任意可行初值，包括内部状态，无需假设任意初值的轨道始终位于边界。若存在另一 $2\pi$ 周期响应，则在任意整数周期后的距离等于初始距离，但右端趋零，故初始距离为零，唯一性推出两解完全相同。因此超临界响应是唯一周期解，且对全部可行初值全局指数吸引。

## 165.4 一圈的精确功与耗散

对上述周期解，由第163章的能量恒等式，周期末 stop 储能不变，故一周期内的输入功等于耗散

$$
W=\int_0^{2\pi}\langle v_p,r'\rangle dt
=a\int_0^{2\pi}\|u_p'\|dt .
$$

利用旋转保内积，

$$
\langle v_p,r'\rangle=R\langle w_p,e_2\rangle
=a^2\lambda_p=a\sqrt{R^2-a^2}.
$$

所以

$$
\boxed{W=2\pi a^2\lambda_p
=2\pi a\sqrt{R^2-a^2}.}
$$

亦可由 play 圆周半径 $\sqrt{R^2-a^2}$ 计算该周期功，因为周期轨道的总变差等于其周长。这个耗散在 $R\downarrow a$ 时连续趋于零，且具有平方根渐近阶。具体地，当 $R=a+\delta$、$\delta\downarrow0$ 时，

$$
W=2\pi a\sqrt{2a\delta+\delta^2}
\sim 2\pi a\sqrt{2a\delta}.
$$

同时指数衰减率 $\lambda_p/2$ 也趋零，故超临界的正指数衰减率不能直接推广至临界半径。

## 165.5 亚临界与临界周期响应及临界收敛实例

若 $R\le a$，考虑常值 play $u_c=c$，其 stop 为 $v_c=r-c$。其可行性等价于 $\sup_t\|r(t)-c\|=R+\|c\|\le a$（在二维中可在圆周上选择与 $c$ 反向的点使距离达到上界；$R=0$ 情形也成立）。此时 $u_c'=0$，故是周期响应。

下面证明常值 play 是全部亚临界及临界周期响应。取参考解 $u_{\rm ref}(t)=0$、$v_{\rm ref}(t)=r(t)$，由 $R\le a$ 知它满足约束及包含式。任意解在 $u'\ne0$ 的有效时刻有 $\|v\|=a$、$u'=\|u'\|v/a$，又参考状态满足 $\|r(t)\|\le a$，于是由恒等式 $2(a^2-\langle v,r\rangle)=\|v-r\|^2+a^2-\|r\|^2$ 得

$$
\langle v-r,u'\rangle
=\frac{\|u'\|}{a}(a^2-\langle v,r\rangle)
\ge\frac{\|u'\|}{2a}\|v-r\|^2.
$$

当 $u'=0$ 时上述不等式亦成立。由于 $v-r=-u$，得

$$
\frac12\frac d{dt}\|u\|^2
\le-\frac{\|u'\|}{2a}\|u\|^2 .
$$

若 $u$ 是周期响应，在一周期内积分，左端为零，故 $\|u'\|\|u\|^2=0$ 几乎处处，因此在 $u\ne0$ 处 $u'=0$。又绝对连续向量函数在其零集合上导数几乎处处为零：对每个坐标，在可微零点且是零集合的非孤立点时，取零点序列构造差商得导数为零；孤立点至多可数。故 $u'=0$ 几乎处处，$u$ 为常值。因此全部周期响应由上述 $c$ 的闭球：

$$
\boxed{u(t)\equiv c,\quad \|c\|\le a-R\qquad(0\le R\le a).}
$$

这些周期响应均无耗散。$R<a$ 时周期解集合为正半径的闭球；$R=a$ 时唯一周期 play 为零。临界情形不可能对所有可行初值具有统一正指数吸引率，以下给出非指数收敛的精确轨道。取 $R=a$、任意 $\phi_0\in(0,\pi)$，令 $b=\cot(\phi_0/2)>0$、$\phi(t)=2\arctan((t+b)^{-1})$、$w(t)=a(\cos\phi(t)e_1+\sin\phi(t)e_2)$、$\lambda(t)=\sin\phi(t)>0$。由于 $\phi'=\cos\phi-1$，沿切向求导及径向分解可验证 $w'=ae_2-Jw-\lambda w$，且 $\|w\|=a$。由共转方程的等价性，$v(t)=Q(t)w(t)$、$u=r-v$ 为真实轨道。因此距唯一周期 stop $v_*(t)=r(t)$ 的误差为 $\|v-v_*\|=2a\sin(\phi/2)=2a/\sqrt{1+(t+b)^2}\sim2a/t$。故此非平凡临界轨道仅以代数速度趋于零，不能用任何正指数率及有限常数对其全时间误差作上界。

## 习题

<div data-mb-exercise="ch165-ex01">

推导圆周输入的共同旋转坐标方程与球形法锥系数。

</div>

<div data-mb-exercise="ch165-ex02">

在 $R>a$ 时求常向量旋转响应，验证真实微分包含式、stop 方向超前角与 play 方向滞后角，以及 play 圆周半径。

</div>

<div data-mb-exercise="ch165-ex03">

对任意可行初值证明超临界旋转解的全轨道指数吸引性及周期解的唯一性。

</div>

<div data-mb-exercise="ch165-ex04">

以输入功积分及 play 路径长度分别计算一周期内的耗散，并求临界半径附近的渐近主项。

</div>

<div data-mb-exercise="ch165-ex05">

证明 $R\le a$ 时全部周期响应恰为合法恒定 play，并说明临界半径与超临界的区别。

</div>

[本章习题解答](SOLUTIONS.md#第一百六十五章)
