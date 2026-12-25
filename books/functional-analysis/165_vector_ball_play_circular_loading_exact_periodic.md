# 第一百六十五章 球形向量 Play–Stop 的圆周加载、稳定旋转响应与循环耗散

上一章研究球形屈服集在直线加载下的轨道。本章考虑输入方向持续旋转的二维情形。圆周加载具有一个精确的临界半径：小于屈服半径时可能完全弹性，超过时出现唯一稳定的持续塑性旋转。利用球形法锥的几何性质，还能得到显式的全初值吸引速度，而无需直接求所有初始轨道。

## 165.1 圆周输入与球形法锥

在平面 $\mathbb R^2$ 中，令屈服集为 $a\overline B$，$a>0$。输入

$$
r(t)=R(\cos t,\sin t),\quad R\ge0,\qquad t\ge0 .
$$

这里 $t$ 是转角，周期 $2\pi$；按固定正角速度改变时间不改变一圈的路径与耗散。记 $Q(t)$ 为旋转矩阵、$J=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$，于是 $Q'=QJ$, $r=RQ(t)e_1$、$r'=RQ(t)e_2$。按第163章，play 状态 $u$、stop 状态 $v=r-u$ 满足

$$
v\in a\overline B,\qquad u'=r'-v'\in N_{a\overline B}(v)
$$

几乎处处成立，任意合法初值有唯一绝对连续解。若 $u'\ne0$，由第164章球形法锥的公式知 $\|v\|=a$ 且 $u'=(\|u'\|/a)v$。若 $u'=0$，可统一写成 $\lambda=0$，于是总有

$$
u'=\lambda v,\quad\lambda= \|u'\|/a\ge0,\qquad
\lambda>0\ \Longrightarrow\ \|v\|=a
$$

几乎处处成立。

将 stop 变换到与输入共同旋转的坐标 $w(t)=Q(-t)v(t)$，求导得到

$$
w'=R e_2-Jw-\lambda w,\qquad \|w\|\le a .
$$

常向量 $w$ 对应原坐标中同角速度转动的 stop 状态。这一自治表示把旋转周期响应的寻找化成代数方程。

## 165.2 超临界半径的精确旋转响应

假设 $R>a$。寻找边界常解 $w_p$、常数 $\lambda>0$ 满足

$$
(\lambda I+J)w_p=R e_2,\qquad\|w_p\|=a .
$$

由于 $J^\mathsf T=-J$、$J^2=-I$，有 $(\lambda I+J)^\mathsf T(\lambda I+J)=(\lambda^2+1)I$。取范数得到 $R^2=(1+\lambda^2)a^2$，所以唯一正 $\lambda$ 为

$$
\lambda_p=\sqrt{(R/a)^2-1}.
$$

利用 $(\lambda_p I+J)^{-1}=(\lambda_p I-J)/(1+\lambda_p^2)$，得

$$
\boxed{w_p=\frac{a^2}{R}(e_1+\lambda_p e_2),\qquad
v_p(t)=Q(t)w_p,\quad u_p(t)=r(t)-v_p(t).}
$$

验证 $\|w_p\|=a$，并由代数方程有 $R e_2-Jw_p=\lambda_p w_p$。因此

$$
u_p'(t)=Q(t)(R e_2-Jw_p)=\lambda_p v_p(t)\in N_{a\overline B}(v_p(t)).
$$

初值合法、两条路径光滑且周期 $2\pi$，由解的唯一性这确是一条真实响应。其 stop 方向相对输入径向有角度 $\arctan\lambda_p$。play 状态的旋转半径为

$$
\|u_p(t)\|=\|R e_1-w_p\|=\sqrt{R^2+a^2-2R(a^2/R)}=\sqrt{R^2-a^2}.
$$

超临界时不仅有持续边界塑性运动，且其 play 路径本身也是圆。

## 165.3 全初值吸引的几何估计

设 $v$ 是同一输入下任意合法初值的 stop 解，$u=r-v$。与上一节的周期解比较。因为同一输入，$v'-v_p'=-(u'-u_p')$；又 $u'\in N_{a\overline B}(v)$ 且 $v_p\in a\overline B$，有 $\langle v-v_p,u'\rangle\ge0$。利用 $u_p'=\lambda_p v_p$，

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

因此 $\frac d{dt}\|v-v_p\|^2\le-\lambda_p\|v-v_p\|^2$ 几乎处处成立。由绝对连续性和乘指数积分因子，

$$
\boxed{\|v(t)-v_p(t)\|\le e^{-\lambda_p t/2}\|v(0)-v_p(0)\|.}
$$

对 play 状态同样成立，因为 $u-u_p=-(v-v_p)$。该指数界适用于任意合法初值，包括内部状态，不需要先证明其一直保持边界。若存在另一 $2\pi$ 周期响应，则在任意整数圈后的差等于初差，但右端趋零，故初差为零，唯一性推出两解完全相同。因此超临界响应是唯一周期解及全初值稳定旋转吸引子。

## 165.4 一圈的精确功与耗散

对上述周期解，由第163章能量等式，周期末 stop 储能不变，故一圈输入功为纯耗散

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

亦可从 play 圆周半径 $\sqrt{R^2-a^2}$ 得出同一数值，因为一圈变差为其周长。这个耗散在 $R\downarrow a$ 时连续趋零，但以平方根方式开启。具体 $R=a+\delta$、$\delta\downarrow0$ 时，

$$
W=2\pi a\sqrt{2a\delta+\delta^2}
\sim 2\pi a\sqrt{2a\delta}.
$$

与此同时收敛指数 $\lambda_p/2$ 也趋零，不能把超临界的统一指数速度延伸至临界半径。

## 165.5 亚临界和临界半径的所有周期响应

若 $R\le a$，取恒定 play $u_c=c$，其 stop 为 $v_c=r-c$。它合法当且仅当 $\sup_t\|r(t)-c\|=R+\|c\|\le a$（在二维中可选择圆上与 $c$ 反向的点达到上界；$R=0$ 情形也成立）。此时 $u_c'=0$，故是周期响应。

证明没有其他周期响应。取参考解 $u_0(t)=0,v_0(t)=r(t)$，它合法因为 $R\le a$。对任意解，若 $u'\ne0$，则 $\|v\|=a,\ u'=\|u'\|v/a$，而 $\|r\|\le a$，所以

$$
\langle v-r,u'\rangle
=\frac{\|u'\|}{a}(a^2-\langle v,r\rangle)
\ge\frac{\|u'\|}{2a}\|v-r\|^2.
$$

当 $u'=0$ 时上式也成立。由于 $v-r=-u$，得

$$
\frac12\frac d{dt}\|u\|^2
\le-\frac{\|u'\|}{2a}\|u\|^2 .
$$

若 $u$ 是周期响应，积分一圈左端为零，故 $\|u'\|\|u\|^2=0$ 几乎处处，这意味着在 $u\ne0$ 处 $u'=0$。而绝对连续向量函数在其零集合上导数几乎处处为零：对每个坐标，在可微零点且是零集合的非孤立点时，沿零点序列求差商得导数零；孤立点至多可数。故 $u'=0$ 几乎处处，$u$ 必为常数。因此全部周期响应恰为上述 $c$ 的闭球：

$$
\boxed{u(t)\equiv c,\quad \|c\|\le a-R\qquad(0\le R\le a).}
$$

它们均无循环耗散。在 $R<a$ 时一般不唯一；在 $R=a$ 时唯一周期 play 为常零，但并未由本节证明超临界那样的正指数吸引速度。下一章将对一般周期输入给出弹性可行交集与塑性吸引之间的精确区分。

## 习题

<div data-mb-exercise="ch165-ex01">

推导圆周输入的共同旋转坐标方程与球形法锥系数。

</div>

<div data-mb-exercise="ch165-ex02">

在 $R>a$ 时求常向量旋转响应，验证真实微分包含式、方向滞后及 play 圆周半径。

</div>

<div data-mb-exercise="ch165-ex03">

对任意初值证明超临界旋转解的全轨道指数吸引及周期唯一性。

</div>

<div data-mb-exercise="ch165-ex04">

以输入功积分及 play 路径长度两种方法独立计算每圈耗散，并求临界半径附近的首项。

</div>

<div data-mb-exercise="ch165-ex05">

证明 $R\le a$ 时全部周期响应恰为合法恒定 play，并说明临界半径与超临界的区别。

</div>

[本章习题解答](SOLUTIONS.md#第一百六十五章)
