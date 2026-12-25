# 第三十七章　让截面可以转动，薄板为什么多出一个振动分支

上一章的经典薄板把截面转角锁定为中面斜率；这使方程简单，却不能单独描述截面转过去而中面还来不及跟上的运动。如果让截面转角做自己的未知量，并把两者不一致时的剪切和转动惯量记下来，平面波会分成两支。一支在长波仍是熟悉的弯曲波，另一支即使没有空间振荡也能振；而且模型不再允许传播速度无界。这一变化可以直接从能量，而不只从图上的曲线读出。

## 37.1　独立的转角带来一项剪切能和一项转动动能

只讨论均匀板的柱面小振动，全部未知量依赖 $x,t$，无预张力。中面横移为 $w$，截面转角为 $\vartheta$，符号取使 $w_x-\vartheta$ 为横向剪切。记 $m=\rho h>0$ 为面质量，$J=\rho h^3/12>0$ 为对应的单位面积转动惯量，$D>0$ 为弯曲刚度，$S>0$ 为剪切刚度。在这种有效板理论中常把 $S$ 写成 $\kappa G h$，其中 $G$ 为剪切模量、$\kappa$ 为模型的剪切修正因子。本章只用 $S>0$，不以某个具体 $\kappa$ 代替三维材料验证。能量密度为
$$
 e=\tfrac12\big(mw_t^2+J\vartheta_t^2+D\vartheta_x^2+S(w_x-\vartheta)^2\big).
 \tag{37.1}
$$
由动能减势能的变分得
$$
 m w_{tt}=S(w_x-\vartheta)_x,\qquad
 J\vartheta_{tt}=D\vartheta_{xx}+S(w_x-\vartheta).
 \tag{37.2}
$$
这是 [Mindlin 原论文](https://doi.org/10.1115/1.4010217)所发展板模型的柱面特例；完整二维板另外还含另一转角的运动，此处不声称两支穷尽完整板谱。

## 37.2　长波分回经典弯曲和刚性截面振荡

**命题 37.1（色散两支及其两端）。** 令 $a_s=S/m,\ a_b=D/J,\ \Omega_0^2=S/J$。对行波 $(w,\vartheta)=(W,\Theta)e^{i(kx-\omega t)}$，两支 $\lambda_\pm=\omega_\pm^2$ 是
$$
 \lambda^2-\big[\Omega_0^2+(a_s+a_b)k^2\big]\lambda+a_s a_b k^4=0
 \tag{37.3}
$$
的两根。对 $k\ne0$，两根严格为正且不同。长波有
$$
 \lambda_-=\frac Dm\,k^4\left[1-\frac{a_s+a_b}{\Omega_0^2}k^2+O(k^4)\right],
 \qquad
 \lambda_+=\Omega_0^2+(a_s+a_b)k^2+O(k^4).
 \tag{37.4}
$$
形式高波数下的两个极限相速度分别为 $\sqrt{\min(a_s,a_b)}$ 与 $\sqrt{\max(a_s,a_b)}$。

**证明。** 代入 (37.2) 后，质量矩阵为 $\operatorname{diag}(m,J)$，刚度矩阵为
$$
 H(k)=\begin{pmatrix}S k^2&iSk\\-iSk&S+Dk^2\end{pmatrix}.
$$
其二次型等于 $Dk^2|\Theta|^2+S|ikW-\Theta|^2$，故 $k\ne0$ 时严格正定。计算广义特征行列式得 (37.3)；非零 $k$ 时质量归一后的非对角项非零，所以两根不同。大根在零点是简单根 $\Omega_0^2$，因此按 $k^2$ 展开；由根和先得 (37.4) 的大根，再用根积 $\lambda_-\lambda_+=a_s a_b k^4$ 得小根及首个修正。最后对 (37.3) 除以 $k^4$，以 $\lambda/k^2$ 为新变量；根趋于 $a_s,a_b$，按大小取平方根即得相速度。即使二者相等，此极限仍成立。$\square$

在弯曲支，第二行还给
$$
 \frac{\Theta}{ikW}=\frac{S}{S+Dk^2-J\lambda_-}
                  =1-\frac DS k^2+O(k^4)
 \qquad (k\to0,\ k\ne0).
$$
这正是转角与斜率逐渐锁定的意思，而不是把两个自由度从定义上强行相等。$k=0$ 时，一支是横向平移的零模，另一支只转不移，由剪切作为回复力、由转动惯量承担加速度，其角频率是 $\Omega_0$。这里的高波数仅为有效方程的数学极限，不能用来断定真实三维板的全部高频分支。

## 37.3　信号不会跑出由两个速度给出的锥

**定理 37.2（柱面模型的有限传播）。** 对全线上的光滑有限能量解，若 $(w,w_t,\vartheta,\vartheta_t)$ 的初值支撑于 $[-R,R]$，则在时刻 $t\ge0$ 它们支撑于 $[-R-c_*t,R+c_*t]$，其中
$$
 c_*=\max\{\sqrt{S/m},\sqrt{D/J}\}.
$$

**证明。** 记 $v=w_t,\ r=\vartheta_t,\ \gamma=w_x-\vartheta,\ \chi=\vartheta_x$。由 (37.2) 和兼容关系 $\gamma_t=v_x-r,\ \chi_t=r_x$，得
$$
 e_t+j_x=0,\qquad j=-S v\gamma-D r\chi .
 \tag{37.5}
$$
因为
$$
 |Sv\gamma|\le \tfrac12\sqrt{S/m}(m v^2+S\gamma^2),\qquad
 |D r\chi|\le \tfrac12\sqrt{D/J}(Jr^2+D\chi^2),
$$
所以 $|j|\le c_* e$。令 $a(t)=R+c_*t$。右侧外域能量的导数为
$$
 \frac{d}{dt}\int_{a(t)}^\infty e\,dx=j(a(t),t)-c_*e(a(t),t)\le0 .
$$
对无限远端可先用平滑截断再取极限；有限能量与 $|j|\le c_* e$ 使截断误差消失。左侧同理，通量号改为 $-j$。初始外域能量为零，故外域 $v,r,\gamma,\chi$ 全为零。对当前外域中的固定 $x$，在所有较早时刻这个点也在外域，积分 $w_t=v,\ \vartheta_t=r$ 即得位移和转角也在那里为零。$\square$

这里的速度上界不是对色散曲线的猜测，而是从局部守恒和移动边界直接取得。它与上一章一致之处在于弯曲长波的首项相同；不同之处在于，这个有剪切自由度的方程拥有有限的信号锥。这就是一个保留低阶近似但改变高频数学性质的例子。

## 习题

<div data-mb-exercise="ch37-ex01">

**37.1　从能量把剪切项的符号定下来。** 变分 $w$ 与 $\vartheta$ 得 (37.2)，然后令 $k=0$，分别解两个空间均匀的运动方程。

</div>

<div data-mb-exercise="ch37-ex02">

**37.2　长波弯曲支是不是总比经典薄板低。** 对任意 $k\ne0$，在广义 Rayleigh 商中试取 $\Theta=ikW$，给出 $\lambda_-$ 的上界，并同无张力的 Kirchhoff–Love 频率比较。

</div>

<div data-mb-exercise="ch37-ex03">

**37.3　两个高波数相速度相等时，分支会不会重合。** 令 $a_s=a_b=a>0$，写出 (37.3) 的显式根，给出 $|k|\to\infty$ 时到 $|k|$ 项的展开。

</div>

<div data-mb-exercise="ch37-ex04">

**37.4　为什么只估到驻点能量还不够。** 对移动右端点和左端点分别写外域能量导数，说明 $|j|\le c_*e$ 如何排除两个方向上的信号越界。

</div>

<div data-mb-exercise="ch37-ex05">

**37.5　用一个矩阵导数重新求群速度。** 在 $k>0$，取 (37.3) 的任一支。证明行波的平均通量与平均能量之比为 $\omega'(k)$，并据此给群速度的绝对上界。

</div>

[查看习题解答](SOLUTIONS.md#第三十七章)
