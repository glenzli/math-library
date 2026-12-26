# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 由命题 1.2，若在 $r$ 接收，则

$$
L=cT\int_s^r\frac{dt}{t}=cT\log(r/s).
$$

令 $q=\exp(L/(cT))>1$，这个方程对每个 $s>0$ 都有唯一解 $R(s)=qs>s$。由命题 1.4，$1+z=a(qs)/a(s)=q$，故 $z=q-1$。

两个波峰的到达间隔为 $R(s+\delta)-R(s)=q\delta$，所以有限间隔比也等于 $q$。这一例恰好相等，是因为固定 $L$ 后，到达时刻是发射时刻的线性函数；并不是因为有限间隔可以普遍代替瞬时比值。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 由命题 1.2，固定 $s>0$ 后，$r>s$ 所能对应的站距是

$$
L(r)=
\begin{cases}
cT\log(r/s), & p=1,\\[3pt]
\displaystyle cT^p\frac{r^{1-p}-s^{1-p}}{1-p}, & p\ne1.
\end{cases}
$$

这个函数连续且严格递增，$r\downarrow s$ 时趋于零。若 $0<p<1$，$r^{1-p}$ 随 $r\to+\infty$ 趋于无穷；若 $p=1$，对数也趋于无穷。由中间值定理，这两种情形下所有 $L>0$ 都可达到。

若 $p>1$，令 $L_*=cT^p s^{1-p}/(p-1)$，则

$$
L(r)=L_*\left(1-\left(\frac sr\right)^{p-1}\right).
$$

有限的 $r>s$ 给出 $0<L(r)<L_*$，而 $r\to+\infty$ 时 $L(r)\to L_*$。因此可接收的范围恰为 $(0,L_*)$，上界不可取。对这个范围内的 $L$，解得 $r/s=(1-L/L_*)^{-1/(p-1)}$。由命题 1.4，

$$
z=\left(1-\frac{L}{L_*}\right)^{-p/(p-1)}-1,
$$

所以 $L\uparrow L_*$ 时 $z\to+\infty$。这是可接收信号的红移极限，不是在 $L_*$ 处收到了红移无穷大的光。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 发射时刻必须满足 $s<2T$。按命题 1.2，

$$
L(s)=cT\left(\frac{\pi}{4}-\arctan\frac{s-T}{T}\right).
$$

它随 $s$ 严格递减，连续地从 $s\to-\infty$ 时的极限 $3\pi cT/4$ 降到 $s\uparrow2T$ 时的极限 $0$。两端都不可取，因此有限发射时刻存在的范围是 $0<L<3\pi cT/4$。

由命题 1.4，

$$
1+z=\frac{2}{1+((s-T)/T)^2}.
$$

在 $s<2T$ 的条件下，分母小于、等于、大于 $2$，分别对应 $0<s<2T$、$s=0$、$s<0$。因为 $L(0)=\pi cT/2$，且 $L(s)$ 严格递减，所以

$$
\begin{array}{c|c}
\text{站距范围} & \text{红移符号}\\ \hline
0<L<\pi cT/2 & z>0\\
L=\pi cT/2 & z=0\\
\pi cT/2<L<3\pi cT/4 & z<0
\end{array}
$$

接收时刻和当时的膨胀率在这三种情形中都没有变。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 取 $\eta>0$ 使 $[r-\eta,r]\subset I$。当 $s$ 从 $r$ 向 $r-\eta$ 移动时，$c\int_s^r dt/a(t)$ 从零连续且严格地增大到一个正值。故对小于该正值的任意 $L>0$，由中间值定理和命题 1.2，存在唯一发射时刻 $s(L)\in(r-\eta,r)$。这个论证对任意足够小的 $\eta$ 成立，因而 $s(L)\to r$ 当 $L\downarrow0$。

由定义 1.5，$(1/a)'=-H/a$。用微积分基本定理和命题 1.4 得

$$
z(L)=\frac{a(r)}{a(s(L))}-1
=a(r)\left(\frac{1}{a(s(L))}-\frac{1}{a(r)}\right)
=a(r)\int_{s(L)}^r\frac{H(t)}{a(t)}\,dt.
$$

再用命题 1.2 将 $L$ 写成积分，得到

$$
\frac{z(L)}{D_{\mathrm r}(L)}
=\frac1c\,
\frac{\displaystyle\int_{s(L)}^r H(t)\,dt/a(t)}
{\displaystyle\int_{s(L)}^r dt/a(t)}.
$$

分式是以 $1/a(t)>0$ 为权的 $H$ 的平均值。它与 $H(r)$ 的差的绝对值不超过 $\sup_{t\in[s(L),r]}|H(t)-H(r)|$。由于 $H$ 连续且 $s(L)\to r$，这个上界趋于零。因此所求极限为 $H(r)/c$；若 $H(r)=0$，极限就是零。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 指数模型中，若发射时刻为 $s<T$，命题 1.2 给出

$$
L=c\int_s^T e^{h(T-t)}\,dt=\frac{c}{h}\bigl(e^{h(T-s)}-1\bigr).
$$

当 $s$ 从 $T$ 向 $-\infty$ 移动时，右端从零连续且严格地增大到无穷，所以任意 $L>0$ 都对应唯一的发射时刻。由例题 1.8 的红移公式，$z_{\mathrm{exp}}=e^{h(T-s)}-1=hL/c$。

对幂律模型，发射时刻须在 $(0,T)$ 内。命题 1.2 给出 $L=cT^p\int_s^T t^{-p}\,dt$。当 $s\downarrow0$ 时，若 $0<p<1$，这个积分式趋于有限上界 $cT/(1-p)$，而任何 $s>0$ 得到的值都严格小于它；若 $p=1$，对数积分发散；若 $p>1$，$s^{1-p}$ 项使积分趋于无穷。由于站距随 $s$ 减小而连续、严格地增大，共同比较的范围在 $0<p<1$ 时是 $(0,cT/(1-p))$，在 $p\ge1$ 时是所有 $L>0$。

在共同范围内，设幂律模型的发射时刻为 $s_{\mathrm p}$。由练习 1.4 的积分式，且 $a_{\mathrm p}(T)=1$，

$$
z_{\mathrm p}
=\int_{s_{\mathrm p}}^T\frac{p/t}{a_{\mathrm p}(t)}\,dt
>\frac pT\int_{s_{\mathrm p}}^T\frac{dt}{a_{\mathrm p}(t)}
=\frac{hL}{c}=z_{\mathrm{exp}}.
$$

不等式严格，是因为 $s_{\mathrm p}<T$，并且在整个 $[s_{\mathrm p},T)$ 上都有 $p/t>p/T$，权重 $1/a_{\mathrm p}(t)$ 也始终为正。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解。** 例题 2.7 中无损光度距离为 $9\ell$，无损通量是 $F_{\mathrm o}=P_{\mathrm e}/[4\pi(9\ell)^2]$。现在实测 $F_{\mathrm{obs}}=F_{\mathrm o}/4$，按定义 2.5 反解得到
$$
D_{\mathrm L,obs}
=\sqrt{P_{\mathrm e}/(4\pi F_{\mathrm{obs}})}
=2\sqrt{P_{\mathrm e}/(4\pi F_{\mathrm o})}
=18\ell.
$$
距离翻倍而非四倍，因为通量与距离平方成反比。题设没有改变光线方向和发射面面积与立体角的关系，按定义 2.3，理想几何上 $D_{\mathrm A}$ 仍为 $\ell$，并未变大。若由于变暗而无法实测角尺度，那是测量能见度问题，不是几何距离变了。定理 2.6 的无损假设在本题不成立，不能用它把新的表观光度距离和几何角直径距离强行等同。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解。** $H(t)\equiv h$，故对每个 $z\ge0$，命题 2.2 给出
$$
D_{\mathrm C}=\frac{cz}{h},\qquad T_{\mathrm{lb}}=\frac{\log(1+z)}h.
$$
于是由命题 2.4 与定理 2.6，
$$
D_{\mathrm A}=\frac ch\frac{z}{1+z},\qquad
D_{\mathrm L}=\frac ch z(1+z).
$$
直接核对：命题 1.4 给 $e^{-h(s-t_0)}=1+z$，而定义 2.1 的时间积分为
$$
c\int_s^{t_0}e^{-h(t-t_0)}dt
=\frac ch(e^{-h(s-t_0)}-1)=\frac{cz}h.
$$
在 $z=1$ 时，真实通量为 $P_{\mathrm e}/[4\pi D_{\mathrm C}^2(1+1)^2]$，除以错误的 $P_{\mathrm e}/(4\pi D_{\mathrm C}^2)$，得到 $1/4$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解。** 将 $\mathcal H$ 代入命题 2.2：
$$
D_{\mathrm C}(z)=\frac c{H_0}\int_1^{1+z}v^{-m}\,dv
=\frac c{H_0}
\begin{cases}
\big((1+z)^{1-m}-1\big)/(1-m),&m\ne1,\\
\log(1+z),&m=1 .
\end{cases}
$$
当 $m=2$，它化为 $(c/H_0)z/(1+z)$，故 $D_{\mathrm A}=(c/H_0)z/(1+z)^2$。其导数为
$$
D_{\mathrm A}'(z)=\frac c{H_0}\frac{1-z}{(1+z)^3}.
$$
所以在 $0\le z<1$ 上递增，在 $z>1$ 上递减，最大值唯一在 $z=1$ 取到，是 $c/(4H_0)$。$D_{\mathrm C}$ 仍对 $z$ 严格递增；角直径距离的下降来自发射时尺度额外乘了 $1/(1+z)$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解。** 用命题 2.2 比较两种 $D_{\mathrm C}$，差除以 $c$ 为
$$
\int_0^z\left(\frac1{\mathcal H_1(\zeta)}-\frac1{\mathcal H_2(\zeta)}\right)d\zeta.
$$
括号连续非负；两个回望时间的差是对同一括号再乘正权 $1/(1+\zeta)$ 后积分，符号相同。命题 2.4 与定理 2.6 在固定 $z$ 分别把共动距离乘上同一个正数 $1/(1+z)$ 与 $1+z$，所以角直径距离与光度距离也有同样的不等式。

若在 $[0,z]$ 上有一点使 $\mathcal H_1<\mathcal H_2$，连续性保证它在该区间内一段正长度的子区间也严格成立，即使这一点是端点。因此每个差都严格为正。若无这样的一点，两个膨胀率在 $[0,z]$ 上相等，四个差都为零。仅有 $H_0$ 相同，并不保证在积分所经过的整个区间相同。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解。** 若实现了这条角直径距离律，依据命题 2.4，$D_{\mathrm C}(z)=(1+z)L_*ze^{-z}$。对 $z$ 求导并与命题 2.2 比较：
$$
\frac c{\mathcal H(z)}=D_{\mathrm C}'(z)=L_*e^{-z}(1+z-z^2).
$$
由于正有限的 $\mathcal H$ 要求右边严格为正，在非负红移上只能取 $0\le z<z_{\max}=(1+\sqrt5)/2$，且候选值为
$$
\mathcal H_*(z)=\frac{c e^{z}}{L_*(1+z-z^2)}.
$$
当 $z=z_{\max}$，右边导数为零，并不是某个正有限 $\mathcal H$ 能达到的值；继续到 $z>z_{\max}$ 则导数为负。

为证可实现性，把这个正光滑表达式保留在 $(-\eta,z_{\max})$ 上，其中 $\eta>0$ 足够小使 $\eta<1$ 且二次因子仍为正。定义
$$
\tau(z)=t_0-\int_0^z\frac{d\zeta}{(1+\zeta)\mathcal H_*(\zeta)}.
$$
$\tau'<0$，因此 $\tau$ 在其开像上有光滑反函数，记为 $z(t)$。令 $a(t)=(1+z(t))^{-1}$，则 $a(t_0)=1$、$a>0$，且由反函数导数，$a'/a=\mathcal H_*(z(t))>0$。这个 $a$ 可用命题 2.2，所得共动距离的导数恰为 $D_{\mathrm C}'(z)$，且在零红移都等于零，因此积分回到要求的 $D_{\mathrm C}$，再除以 $1+z$ 就回到给定 $D_{\mathrm A}$。这里的构造只要求一个平直的运动学模型，并不要求尺度因子来自第三章指定的成分方程。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。** 纯尘埃有 $\gamma=3/2$，纯辐射有 $\gamma=2$。在 $1+z=4$ 时，$\mathcal H(z)=H_0(1+z)^\gamma$ 分别给 $8H_0$ 和 $16H_0$。由推论 3.4，
$$
\begin{array}{c|c|c}
 & T_{\mathrm{lb}}(3) & D_{\mathrm C}(3)\\ \hline
\text{尘埃} & (1-4^{-3/2})/[(3/2)H_0]=7/(12H_0)
            & (2c/H_0)(1-4^{-1/2})=c/H_0\\[3pt]
\text{辐射} & (1-4^{-2})/(2H_0)=15/(32H_0)
            & (c/H_0)(1-4^{-1})=3c/(4H_0).
\end{array}
$$
在本书的归一化下，$D_{\mathrm C}$ 正是接收时的实际站距，故同样红移下纯尘埃模型的源站距更大；回望时间也更长。也可用练习 2.4 的比较法核对符号：对每个正红移，纯辐射模型的 $\mathcal H$ 更大，所以积分更小。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** $w=-4/3$ 给 $\gamma=-1/2$。由定理 3.3，
$$
a(t)=\left(1-\frac{H_0}{2}(t-t_0)\right)^{-2},\qquad
-\infty<t<t_{\mathrm F}=t_0+\frac{2}{H_0}.
$$
因此未来剩余时间是 $2/H_0$，而 $q=\gamma-1=-3/2$，表示膨胀还在加速。对任一 $z\ge0$，令 $a(s)=1/(1+z)$，开正平方根后得
$$
1-\frac{H_0}{2}(s-t_0)=\sqrt{1+z},\qquad
T_{\mathrm{lb}}(z)=\frac2{H_0}(\sqrt{1+z}-1).
$$
每个有限 $z\ge0$ 都给出一个有限的 $s\le t_0$；取命题 1.2 给出的共动距离便有相应径向观测，在 $z=0$ 取零距离的连续极限。随着 $z\to\infty$，$s\to-\infty$，故回望时间无界。这与未来端点有限不矛盾，两者考查的是同一时间解的相反两端。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** 命题 3.2 给
$$
q=\frac{\rho_{\mathrm m}+2\rho_{\mathrm r}}{2(\rho_{\mathrm m}+\rho_{\mathrm r})}
=\frac{\rho_{\mathrm m}}{\rho_{\mathrm m}+\rho_{\mathrm r}}\frac12
 +\frac{\rho_{\mathrm r}}{\rho_{\mathrm m}+\rho_{\mathrm r}}.
$$
所以它是 $1/2$ 与 $1$ 按当时密度加权的平均，两密度相等时 $q=3/4$。给定参数下，命题 3.5 给 $a=\Omega_{\mathrm r}/\Omega_{\mathrm m}=1/4$，故 $z=3$。此时
$$
\mathcal H(3)
=H_0(1/4)^{-2}\sqrt{1/5+(4/5)(1/4)}
=16H_0\sqrt{2/5}.
$$
再代入距离式，得到
$$
D_{\mathrm C}(3)=\frac{3c}{2H_0(1+\sqrt{2/5})},\qquad
D_{\mathrm L}(3)=4D_{\mathrm C}(3)=\frac{6c}{H_0(1+\sqrt{2/5})}.
$$
两密度相等并不等于两个成分对 $q$ 的加权数值相同：辐射的系数是 $1$，尘埃的是 $1/2$。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 记 $r=\Omega_{\mathrm r}$、$m=\Omega_{\mathrm m}=1-r$，其中 $r,m\in[0,1]$。由命题 3.2 和 3.5，年龄积分为
$$
T_{\mathrm{age}}=\frac1{H_0}\int_0^1\frac{u\,du}{\sqrt{r+mu}}.
$$
因为 $u\le r+mu\le1$（$0<u\le1$），被积函数夹在 $u$ 和 $\sqrt u$ 之间，故积分收敛，积分上下界分别是 $1/2$ 与 $2/3$。当 $0<r<1$，对 $0<u<1$ 两个界都严格；当 $r=1$，取下界；当 $r=0$，取上界。

若 $m>0$，换元 $v=\sqrt{r+mu}$，则 $du=2v\,dv/m$ 且 $u=(v^2-r)/m$，所以
$$
T_{\mathrm{age}}
=\frac{2}{H_0m^2}\int_{\sqrt r}^1(v^2-r)\,dv
=\frac{2(1-3r+2r^{3/2})}{3H_0(1-r)^2}.
$$
这一步在 $r=0$ 时可以先对正下限作换元再令下限趋零，所得相同。分子有因式 $(1-\sqrt r)^2(1+2\sqrt r)$，分母中的 $(1-r)^2=(1-\sqrt r)^2(1+\sqrt r)^2$。约分后
$$
T_{\mathrm{age}}=\frac{2(1+2\sqrt r)}{3H_0(1+\sqrt r)^2}.
$$
它在 $r=0$ 给出 $2/(3H_0)$，并在 $r\uparrow1$ 时趋于 $1/(2H_0)$。完全辐射的情形直接积分也是 $1/(2H_0)$，所以约分后的式子适用于两个纯成分端点，无须在 $r=1$ 处使用原来的零分母。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。** 尘埃为 $P_{\mathrm m}=0$，真空能量为 $P_\Lambda=-\rho_\Lambda$，故加速度式中 $\sum_j(\rho_j+3P_j)=\rho_{\mathrm m}-2\rho_\Lambda$。由密度规律，这个量除以正的总初始能量密度等于
$$
\Omega_{\mathrm m}a^{-3}-2\Omega_\Lambda.
$$
它随 $a>0$ 严格递减，由 $+\infty$ 趋向 $-2\Omega_\Lambda<0$。因 $a$ 随时间增加而且加速度式有负的系数，早期加速度为负，转折后为正，且只有一次转折。给定的两个分数在 $a(t_0)=1$ 给 $1/3-4/3=-1<0$，所以现在的加速度为正。解零点得
$$
a_{\mathrm{tr}}=\left(\frac{\Omega_{\mathrm m}}{2\Omega_\Lambda}\right)^{1/3}
=4^{-1/3},\qquad z_{\mathrm{tr}}=4^{1/3}-1.
$$
一般正参数下，转折在观察时刻之前恰当且仅当 $a_{\mathrm{tr}}<1$，即 $\Omega_{\mathrm m}<2\Omega_\Lambda$。等号对应现在，反向不等式对应未来转折，未来转折不能作为当前收到的某个过去发射事件。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解。** 尘埃 $w=0$、$\gamma=3/2$，故现在 $R_{\mathrm p}=2c/H_0$，事件视界没有有限半径。辐射 $w=1/3$、$\gamma=2$，故 $R_{\mathrm p}=c/H_0$，事件视界也没有有限半径。两个模型的 Hubble 半径都为 $c/H_0$，因其定义只看当前 $H_0$。在纯辐射这个幂律中，Hubble 半径和粒子视界半径数值相同，但一个由当前退行速率定义，一个由整段过去的光路积分定义。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解。** 沿入射径向零间隔曲线，在到达之前，
$$
\chi(t)=3-\int_1^t s^{-2/3}\,ds=3(2-t^{1/3}).
$$
所以它在 $t=8$ 到达原点，切片半径为 $R(t)=3(2t^{2/3}-t)$，在 $1\le t\le8$ 的导数为 $4t^{-1/3}-3$。开始时 $R'(1)=1>0$，且 $R(1)=3$ 比 $R_H(1)=c/H(1)=3/2$ 大。导数在 $t=(4/3)^3=64/27$ 由正变负，故最大切片半径是 $32/9$，此时按 (4.2) 正好有 $R=R_H$。共动半径却从头到尾在下降，局部的光速也没有变号。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解。** 这里 $\gamma=\tfrac32(1-5/3)=-1$，所以第三章给
$$
a(t)=[1-H_0(t-t_0)]^{-1},\qquad t<t_+=t_0+1/H_0 .
$$
由 $\gamma<1$，现在粒子视界没有有限半径，而事件视界实际半径为 $c/[H_0(1-(-1))]=c/(2H_0)$。也可直接将 $1/a=1-H_0(t-t_0)$ 从 $t_0$ 积到 $t_+$ 验证。它是 $R_H(t_0)=c/H_0$ 的一半。这只给出正尺度时域内的未来可达界；积分终点本身不在模型中，不可把到达它当作可观测事件。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解。** 这里 $1/a(t)=t_*/t$，其在 $t=0$ 附近与在无穷远的积分都按对数发散，所以两种视界都没有有限共动界。给定发射时刻 $s$ 和间距 $\chi$，到达时刻 $t$ 满足
$$
\chi=c t_*\log(t/s),\qquad t=s\exp\!\left(\frac{\chi}{ct_*}\right).
$$
只要 $\chi$ 有限，这个到达时刻就有限；但固定 $s,\chi>0$ 时它严格晚于 $s$，且随 $\chi$ 增大而迅速变晚。没有有限事件视界只说对每个有限间距最终有机会到达，不说在任意给定的较早期限内也能到达。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解。** 在膨胀支上，以 $u$ 作为尺度因子积分，$ds/a(s)=du/[u^2H(u)]$。当 $u\downarrow0$ 时，有 $H(u)\ge H_0\sqrt{\Omega_{\rm m}}\,u^{-3/2}$，故 $1/(u^2H(u))\le u^{-1/2}/(H_0\sqrt{\Omega_{\rm m}})$，保证下端积分收敛。对大 $u$，记 $H_\infty=H_0\sqrt{\Omega_\Lambda}>0$，有 $H(u)\ge H_\infty$，因而上端被 $1/(H_\infty u^2)$ 控制，也收敛。$H(u)$ 随尺度递减至 $H_\infty$，所以对 $u\ge a$，$H_\infty\le H(u)\le H(a)$。由 $\int_a^\infty u^{-2}\,du=1/a$，得
$$
\frac{c}{H(a)}\le
R_{\mathrm e}(a)=ac\int_a^\infty\frac{du}{u^2H(u)}
\le\frac{c}{H_\infty}.
$$
两边趋于同一常数 $c/H_\infty$，给出所求极限。早期与晚期由不同成分控制，故两种视界都有限并不与单成分表相冲突。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。** 此时 $1+z=t_0/s$，所以 $\mathcal H(z)=H_0(1+z)$。令 $d=c/H_0$，得到 $\chi=d\log(1+z)$、$\sqrt{-K}=1/d$。由负曲率分支及 (5.3)，
$$
\begin{aligned}
D_{\mathrm M}&=d\sinh(\log(1+z))=\tfrac d2[(1+z)-(1+z)^{-1}],\\
D_{\mathrm A}&=\tfrac d2[1-(1+z)^{-2}],\\
D_{\mathrm L}&=\tfrac d2[(1+z)^2-1]=d(z+z^2/2).
\end{aligned}
$$
若误用平直关系 $D_{\mathrm M}=\chi$，光度距离就成了 $d(1+z)\log(1+z)$。对 $z>0$，因 $\sinh x>x$ 当 $x>0$，真实的横向距离及它换算出的光度距离都严格大于这个误值。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** 两者有同样的 $\chi(z)$，且由 $\mathcal H(z)=H_0+O(z)$，得 $\chi(z)=(c/H_0)z+O(z^2)$。将 (5.4) 分别用于两个曲率再相减，
$$
D_{\mathrm M,1}(z)-D_{\mathrm M,2}(z)
=-\frac{K_1-K_2}{6}\left(\frac c{H_0}\right)^3 z^3+O(z^4).
$$
若仅 $H_0$ 相同，$\mathcal H_i'(0)$ 可以不同。展开倒数再积分得 $\chi_i=(c/H_0)z-[c\mathcal H_i'(0)/(2H_0^2)]z^2+o(z^2)$。因此 $\chi_1-\chi_2$ 本身就可能有非零的二阶项，未必等到纯曲率的三阶项才有差别。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** 在 $\chi=\pi/(4\sqrt K)$ 与 $\chi=3\pi/(4\sqrt K)$，正弦值同为 $1/\sqrt2$，故 $D_{\mathrm M}$ 都等于 $1/\sqrt{2K}$。但 $\mathcal H D_{\mathrm M}'/c=S_K'(\chi)=\cos(\sqrt K\chi)$，在前一点是 $1/\sqrt2$、后一点是 $-1/\sqrt2$。平方量在两点相同；要分清是过最大横截面之前还是之后，需要知道光路上的位置，或者保留有初值和未平方导数的几何方程。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。** 令 $d=c/H_0$，则 $\mathcal H D'/c=1+z$，且 $D^2=d^2 z^2$。故
$$
K_{\mathrm{dist}}(z)=\frac{1-(1+z)^2}{d^2 z^2}
=-\frac{1}{d^2}\left(1+\frac{2}{z}\right).
$$
在任意 $z>0$，导数为 $2/(d^2 z^2)>0$，所以没有一个正长度的红移区间可使它等于常数。即使两份数据各自看起来平滑并满足近端一阶归一，它们也不能在同一个常曲率运动学模型的任何该类区间上同时成立。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解。** 在拼接点左侧，$S_K$ 的值为 $1/\sqrt K$、导数为零，右侧常数具有同一值和导数，故拼接函数为 $C^1$。左侧满足正弦的平方恒等式；右侧导数为零，且 $K D^2=1$，因此平方式在全段成立，连拼接点也成立。但左侧二阶导数的极限为 $-K/\sqrt K=-\sqrt K$，右侧二阶导数恒为零，函数不是 $C^2$。正曲率的光球截面到半球后应开始收缩，不会卡在最大值。定理 5.2 要求二阶关系，在 $\chi$ 坐标即 $D_{\chi\chi}=-KD$，这在右侧常数段显然不成立；对真正的二阶方程从原点初值出发又有唯一解，故不会得到这个拼接。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解答。** 令 $\mathbf e_1$ 为第一个坐标方向的单位向量，取
$$
\phi=-\frac{4\pi G a^2\overline\mu}{k^2}D(t)\cos(kx_1),\qquad
\mathbf u=-\frac{a\dot D}{k}\sin(kx_1)\mathbf e_1.
$$
因为 $\Delta\cos(kx_1)=-k^2\cos(kx_1)$，势满足 Poisson 方程。速度散度为 $-a\dot D\cos(kx_1)$，故 $-a^{-1}\nabla\cdot\mathbf u=\partial_t\delta$。只余动量方程。其左端是 $-a(\ddot D+2H\dot D)\sin(kx_1)\mathbf e_1/k$，由 (6.3) 等于 $-(4\pi G a\overline\mu D/k)\sin(kx_1)\mathbf e_1$；后者正是 $-a^{-1}\nabla\phi$。这两场均没有零模。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解答。** 设 $D=A(t/t_\star)^{2/3}+B(t/t_\star)^{-1}$。给定初值分别化为 $A+B=d$ 与 $\tfrac23 A-B=t_\star e$。解得
$$
A=\tfrac35(d+t_\star e),\qquad B=\tfrac15(2d-3t_\star e).
$$
当 $e=0$ 且 $d>0$，初始时刻增长支占 $3/5$、衰减支占 $2/5$。开始时两支的斜率一正一负恰好抵消，这不表示增长支的系数为零。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解答。** 对线性动量方程取旋度。$H$ 只依赖时间，势梯度的旋度为零，故 $\partial_t\boldsymbol\zeta+H\boldsymbol\zeta=0$。这等价于 $\partial_t(a\boldsymbol\zeta)=0$，所以在固定共动位置上 $\boldsymbol\zeta(t)=a(t_0)\boldsymbol\zeta(t_0)/a(t)$。在固定时刻 $\nabla_{\mathbf r}=a^{-1}\nabla_{\mathbf x}$，均匀 Hubble 流 $H\mathbf r$ 的物理旋度也为零，于是对总物理速度求旋度得到 $a^{-1}\boldsymbol\zeta$，沿对应共动位置按 $a^{-2}$ 衰减。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解答。** 由 Poisson 方程，势系数为 $-4\pi G a^2\overline\mu D/|\mathbf k|^2$。背景质量密度满足 $\overline\mu\propto a^{-3}$，固定波矢后势系数只差一个常数便是 $a^{-1}D$。因此增长支 $D\propto a$ 给常量，衰减支 $D\propto a^{-3/2}$ 给 $a^{-5/2}$。前者并不矛盾：源是实际质量密度差 $\overline\mu D$，而共动 Poisson 方程还把物理坐标的二阶导数换成了共动导数，引入因子 $a^2$，两者结合在这个模态里正好抵消。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解答。** 乘上 $a^2$ 便得
$$
\frac{d}{dt}(a^2\dot D)=4\pi G a^2\overline\mu D.
$$
在 $D>0$ 的区间中，右端严格为正，所以若 $a(t_0)^2\dot D(t_0)\ge0$，任何稍晚时刻的 $\dot D$ 都严格为正，只要此前 $D$ 一直为正。假设 $D$ 有第一个零点，零点之前 $D$ 一直增加，因此达到该点前始终不低于 $D(t_0)>0$，由连续性矛盾。故在共同的模型时间区间后段始终严格增加。仅有 $D(t_0)>0$ 不够：纯尘埃的 $D(t)=(t/t_0)^{-1}$ 恒正却严格衰减。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解答。** $dt/dy=(\dot y)^{-1}=\sqrt2\,y/(H_{\mathrm{eq}}\sqrt{1+y})$，在零附近可积。用 $z+1$ 代换积分变量，
$$
t(y)=\frac{\sqrt2}{H_{\mathrm{eq}}}\int_0^y\frac{z}{\sqrt{1+z}}\,dz
=\frac{\sqrt2}{H_{\mathrm{eq}}}
\left(\tfrac23(1+y)^{3/2}-2\sqrt{1+y}+\tfrac43\right).
$$
当 $y\downarrow0$，积分的被积函数与 $z$ 渐近相等，$t(y)\sim (\sqrt2/(2H_{\mathrm{eq}}))y^2$；当 $y\to\infty$，闭式的首项给 $t(y)\sim(2\sqrt2/(3H_{\mathrm{eq}}))y^{3/2}$。取反函数后，因为 $y=a/a_{\mathrm{eq}}$，早期 $a$ 正比于 $t^{1/2}$ 至主阶，晚期为 $t^{2/3}$；这对应辐射和尘埃各自主导背景的情形，而不是在 $y=1$ 突然切换。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解答。** 写 $s=\sqrt{1+y}$、$L(y)=\log[(s+1)/(s-1)]$。由 $s'=1/(2s)$，
$$
L'=\frac1{2s}\left(\frac1{s+1}-\frac1{s-1}\right)=-\frac1{ys}.
$$
再求导：
$$
\left(L-\frac{3s}{D_+}\right)'
=-\frac1{ys}-\frac{3}{2sD_+}+\frac{9s}{2D_+^2}
=\frac{-D_+^2-(3y/2)D_++(9y/2)s^2}{ysD_+^2}
=-\frac1{ysD_+^2}.
$$
最后一式用 $D_+=1+3y/2$ 和 $s^2=1+y$ 展开即可。$y\to\infty$ 时，$L\to0$ 且 $s/D_+\to0$。因此该函数就是从 $y$ 到无穷远的相应积分，乘回 $D_+$ 得所求式。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解答。** 记 $w(y)=1/(y\sqrt{1+y})$。它严格递减，$D_+$ 正，故 (7.2) 直接给 $D_->0$。再记 $R(y)=\int_y^\infty w(z)D_+(z)^{-2}\,dz$。因 $z>y$ 时 $w(z)<w(y)$，有
$$
R(y)<w(y)\int_y^\infty(1+3z/2)^{-2}\,dz=\frac{2w(y)}{3D_+(y)}.
$$
所以 $D_-'=\tfrac32 R-w(y)/D_+(y)<0$。这一导数不存在从正变负或从负变正的时刻；“衰减支”在此归一化下确实随膨胀一直递减。早期它的对数是 $\log(1/y)$，不能把符号换成 $\log y$ 而仍说这是同一个正基函数。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解答。** 因 $y=a/a_{\mathrm{eq}}$，对 $\log a$ 微分就是 $y\,d/dy$。故
$$
f(y)=\frac{yD_+'(y)}{D_+(y)}=\frac{3y}{2+3y},\qquad
f(1)=\tfrac35,\qquad f'(y)=\frac{6}{(2+3y)^2}>0.
$$
在 $y\downarrow0$ 与 $y\to\infty$ 分别趋于 $0$ 与 $1$；只有在晚期才渐近到纯尘埃增长率。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解答。** 初值要求
$$
\begin{pmatrix}D_+(1)&D_-(1)\\D_+'(1)&D_-'(1)\end{pmatrix}
\binom A B=\binom 1 0.
$$
行列式为 $W(1)=-1/\sqrt2$，所以 $A=D_-'(1)/W(1)$，$B=-D_+'(1)/W(1)=3\sqrt2/2$。由练习 7.2，
$$
D_-'(1)=\tfrac32\log(3+2\sqrt2)-4/\sqrt2,\qquad
A=4-\tfrac{3\sqrt2}{2}\log(3+2\sqrt2).
$$
具体地，$s(1)=\sqrt2$，对 $D_+L-3s$ 求导得 $D_+' L-D_+/(ys)-3/(2s)$，在 $y=1$ 代入即可。$B\ne0$，所以不是纯增长支；初始斜率为零是两个基解的斜率互相抵消。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解答。** 当 $\Lambda_*=0$，$H(s)=\sqrt M\,s^{-3/2}$，故
$$
\int_0^a\frac{ds}{s^3H(s)^3}
=M^{-3/2}\int_0^a s^{3/2}\,ds=\frac{2 a^{5/2}}{5M^{3/2}}.
$$
乘式 (8.2) 的因子便得 $D_+=a$，所以 $f=d\log a/d\log a=1$。又 $\dot D_+=aH$、$\dot H=-(3/2)M a^{-3}$，故
$$
H\dot D_+-\dot H D_+
=aH^2+\tfrac32 M a^{-2}=\tfrac52 M a^{-2},
$$
与定理中的 Wronski 行列式相同。这里用的是时间导数；若改成对 $a$ 求导，行列式会多除以 $\dot a$。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解答。** 加入 $C a^{-4}$ 后，$2H\dot H=(-3M a^{-4}-4C a^{-5})aH$，即
$$
\dot H=-\tfrac32M a^{-3}-2C a^{-4},\qquad
\ddot H=\bigl(\tfrac92M a^{-3}+8C a^{-4}\bigr)H.
$$
由于引力源仍只计尘埃，$4\pi G\overline\mu_{\mathrm m}=\tfrac32M a^{-3}$。三项相加，物质部分 $\tfrac92-3-\tfrac32$ 恰为零，辐射部分却留下 $4C a^{-4}H$，严格正。因此这个 $H$ 不再是扰动方程的一支解，设 $D=HR$ 后也不能消掉全部不含 $R$ 导数的项。辐射仍影响背景的近似模型应像第七章那样重新解。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解答。** 因 $\Omega_{\mathrm m}=1/(1+x)$、$x_N=3x$，有
$$
(\Omega_{\mathrm m})_N=-\frac{3x}{(1+x)^2}
=-3\Omega_{\mathrm m}(1-\Omega_{\mathrm m}).
$$
早期 $\Omega_{\mathrm m}=1-x+O(x^2)$、$h=-3/2+(3/2)x+O(x^2)$。将可微的早期展开 $f=1-cx+O(x^2)$ 代入 (8.3)，左侧各项依次为 $-3cx$、$1-2cx$、$1/2+(3/2-c/2)x$，各自未列的高阶项为 $O(x^2)$。右侧为 $3/2-(3/2)x+O(x^2)$，所以比较一次项，
$$
\tfrac32-\tfrac{11}2c=-\tfrac32,\qquad c=\tfrac6{11}.
$$
由 (8.5) 取对数再对 $N$ 求导也给同一系数。这里只是在早期的小 $x$ 展开中比较系数，不把它用于任意真空主导的时刻。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解答。** 写 $H_\Lambda=\sqrt{\Lambda_*}$、$I(a)=\int_0^a ds/(s^3H(s)^3)$，并记其有限正极限为 $I_\infty$。在高端，$H(a)=H_\Lambda+O(a^{-3})$，且
$$
I_\infty-I(a)=\frac{1}{2H_\Lambda^3 a^2}+O(a^{-5}).
$$
后式由把被积函数写成 $H_\Lambda^{-3}s^{-3}+O(s^{-6})$ 后逐项积分得到。于是
$$
D_\infty-D_+(a)
=\tfrac52M\bigl[(H_\Lambda-H(a))I_\infty+
                   H(a)(I_\infty-I(a))\bigr]
=\frac{5M}{4\Lambda_*}a^{-2}+O(a^{-3}).
$$
$H$ 自身的改变只在 $a^{-3}$ 阶出现，不是首项。要计算 $f$，直接对式 (8.2) 求 $a$ 导数，不能只凭一个未经导数验证的余项展开：
$$
a\,\frac{dD_+}{da}=\tfrac52M\left[aH'(a)I(a)+\frac1{a^2H(a)^2}\right]
=\frac{5M}{2\Lambda_*}a^{-2}+O(a^{-3}).
$$
由于 $D_+\to D_\infty>0$，所以 $f\to0$。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解答。** 线性连续性方程给 $\Theta=-\partial_t\delta$。纯增长模态写成 $\delta=D_+(a)C(\mathbf x)$（取固定的实或复模态形状），因此
$$
\Theta/H=-\frac{1}{H}\frac{\dot D_+}{D_+}\delta=-f\delta .
$$
即使某位置恰有 $\delta=0$，这个乘法关系也成立，不必在该点除以 $\delta$。由 $f=d\log D_+/d\log a$，
$$
\frac{D_+(a_2)}{D_+(a_1)}
=\exp\left(\int_{a_1}^{a_2} f(a)\frac{da}{a}\right).
$$
命题 8.2 中 $Y=D_+/a$ 严格下降，即 $f-1=d\log Y/d\log a<0$。所以这条积分严格小于 $\log(a_2/a_1)$，相应增长倍数也严格小于纯尘埃的 $a_2/a_1$。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解答。** 平移 $\mathbf s$ 只把 $\Theta$ 改为 $\Theta+\mathbf k_0\cdot\mathbf s$，以 $2\pi$ 为模仍均匀，故分布不变。将余弦写成两个指数，
$$
\delta_{\mathbf k_0}=(A/2)e^{i\Theta},\qquad
\delta_{-\mathbf k_0}=(A/2)e^{-i\Theta}.
$$
于是 $P_L(\pm\mathbf k_0)=L^3 A^2/4$，其他波矢的功率为零。高斯窗分别将两项的功率乘 $e^{-R^2|\mathbf k_0|^2}$，式 (9.3) 给方差 $A^2e^{-R^2|\mathbf k_0|^2}/2$。它也等于平滑后的余弦幅度的平方除以二，不依赖于选哪一个空间位置。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解答。** 因 $D_+(a),D_-(a)$ 可取实值，展开模平方得到
$$
P_L(\mathbf k,a)=L^3\left[
D_+^2\mathbb E|U_{\mathbf k}|^2+D_-^2\mathbb E|V_{\mathbf k}|^2
+2D_+D_-\operatorname{Re}\mathbb E(U_{\mathbf k}\overline{V_{\mathbf k}})
\right].
$$
交叉项不一定为零，也不一定正。在纯尘埃模型取 $D_+=a,D_-=a^{-3/2}$ 且 $V_{\mathbf k}=-U_{\mathbf k}$，其中 $\mathbb E|U_{\mathbf k}|^2>0$。那么 $a=1$ 时系数和功率均为零；$a>0,a\ne1$ 时，$a-a^{-3/2}\ne0$，功率严格正。用参考时刻 $a=1$ 的零功率乘任意有限的公共倍率，不可能得到后面的正功率，故不能套用式 (9.2)。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解答。** 记 $c_0=b^2+R^2>0$，平滑之后的谱是 $A e^{-c_0|\mathbf k|^2}$。各坐标的傅里叶积分分别给 $\int_{\mathbb R}e^{-c_0 k_i^2-ik_i r_i}dk_i=\sqrt{\pi/c_0}\,e^{-r_i^2/(4c_0)}$，故两点相关为
$$
C_R(\mathbf r)=\frac{A}{(4\pi c_0)^{3/2}}e^{-|\mathbf r|^2/(4c_0)} .
$$
令 $\mathbf r=0$ 得方差 $A/(4\pi(b^2+R^2))^{3/2}$。当 $R=b$ 时，$c_0$ 由不另平滑时的 $b^2$ 变为 $2b^2$，方差比是 $2^{-3/2}$；相同的指数宽度增加也能从相关函数的位置变量中读到。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解答。** 由式 (9.5)，方差随 $R$ 按 $R^{-(n+3)}$ 缩放。$n=-2$ 时，尺度加倍使方差乘 $1/2$、均方根乘 $1/\sqrt2$；$n=1$ 时则分别乘 $1/16,1/4$。在 $n=-3$ 时，(9.4) 的被积函数在 $k\downarrow0$ 与常数乘 $1/k$ 渐近，这一端的对数发散便无法通过任何有限正 $R$ 的高斯窗去掉，因为窗在 $k=0$ 的值始终是 $1$。要让这个理想模型得到有限方差，应改低波数模型或另设低波数截止，而不是只继续增大平滑尺度。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解答。** 两个窗的倍率相乘为
$$
e^{-R_1^2|\mathbf k|^2/2}e^{-R_2^2|\mathbf k|^2/2}
=e^{-(R_1^2+R_2^2)|\mathbf k|^2/2},
$$
所以等效半径为 $\sqrt{R_1^2+R_2^2}$。共同的增长因子在每个模态里只是再乘一个标量，与窗倍率的乘法次序可换。若增长因子改为确定的 $D_{\mathbf k}$，它仍不耦合不同波矢，因此和窗依旧逐项交换。但方差中的每项要另乘 $|D_{\mathbf k}|^2$，通常不能提到求和或积分外；不同的窗口会按不同权重平均这些倍率。交换顺序是逐模态对角性的问题，是否有共同方差倍率则另外取决于各模式的增长是否相同。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解 10.1。** 直接积分得 $\widehat w_L(s)=\sin(sL/2)/(sL/2)$，在 $s=0$ 按连续延拓取 $1$，也是窗总质量。基准宽度一的窗是单位长度的指示函数，平方积分为一，所以 $LP_{w_L}(k)\to P(k,0)$，前提是该径向截面有界并在零点连续。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解 10.2。** 薄窗极限分母中根号的量为 $\sqrt{\sigma^2/2}$；$L=\sigma$ 时分母相应为 $\sqrt{3\sigma^2/2}$。其余因子相同，故功率之比 $1/\sqrt3$。横向波数的因子 $A(k)$ 不改变此比。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解 10.3。** (10.2) 未用 $\int w=1$，仍成立。因为 $\widehat w(0)=0$，对每个固定 $s$ 有 $|\widehat w(Ls)|^2\to0$；仍以 $\|w\|_1^2P(k,s)$ 作为可积控制，故薄窗极限为零。两个很薄且归一的窗口相减，才出现这个零，而不是任一单窗的功率都趋零。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解 10.4。** $w(z-d)$ 的变换是 $e^{-isd}\widehat w(s)$，相位模为一，故 (10.2) 的每项完全不变。这个论断不要求固定横向波数的谱截面为偶函数；径向平移只改相位的事实已经足够。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解 10.5。** 两谱在 $s=0$ 都是 $A(k)$，故同一窗的厚窗归一化极限均为 $A(k)\|w\|_2^2$。薄窗极限分别是 $A(k)\sqrt\pi/(2\pi)$ 与 $A(k)\sqrt\pi/(4\pi)$，比为 $2:1$（当 $A(k)>0$）。因此在有功率的横向波数，只留厚窗极限分不开二者，把薄窗极限也保存则可区别这两例。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解 11.1。** 比值为 $e^{-d^2/(4B)}$，把指数设为 $-1$ 得 $d=2\sqrt{B}=2\sqrt{L^2+\sigma^2/2}$。在 $\sigma$ 固定时，增加 $L$ 会把该位移推大；这里只对比归一化衰减，未说零位移的功率也变大。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解 11.2。** 薄窗中 $|\widehat w_L|^2\to1$，在有限谱区间可交换极限和积分。得 $C(d)=(A/\pi)\sin(Kd)/d$、$C(0)=AK/\pi$，归一比为 $\sin(Kd)/(Kd)$（零处取一）。例如 $d=3\pi/(2K)$ 时比值为 $-2/(3\pi)<0$。原谱非负并不排除相隔两层的互谱为负。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解 11.3。** 在 $[-R,R]$ 上可取 $b=e^{-L^2R^2/2}$，故因子为 $\sqrt{2\pi}e^{L^2R^2}$。窗口虽无零频段，远端乘子却迅速趋零，逐步扩展恢复带宽会使这个界的放大因子无界；11.2 节最后的高频谱差也说明不存在一个无带宽限制的统一常数。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解 11.4。** 用偶性，逆变换为 $\pi^{-1}\int_0^K(1-s/K)\cos(sz)\,ds$。分部积分得 $(1-\cos Kz)/(\pi K z^2)$，在 $z=0$ 连续取 $K/(2\pi)$。它实、非负，且远处 $O(z^{-2})$，所以可积；由 Fourier 反演，它的变换正是所给连续三角窗。取 $p_1(s)=e^{-s^2}$ 与 $p_2(s)=e^{-s^2}+\mathbf1_{\{K+1<|s|<K+2\}}$。两截面皆非负可积；不同部分在窗为零的区间，故乘窗平方后相同，所有 $C(d)$ 均相同。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解 11.5。** 两窗变换为 $e^{-isd_1}\widehat w(s)$ 和 $e^{-isd_2}\widehat w(s)$；(11.1) 中前一个取共轭、后一个原样，因此乘积为 $|\widehat w(s)|^2e^{-is(d_2-d_1)}$，其中只含间距。交换窗口会使间距取反，故互谱取复共轭；当径向谱截面是偶函数时它本来是实数，于是交换不改变数值。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 题解。** $P_0=1$ 给 $j_0(t)=\sin t/t$；$P_1(u)=u$ 使 $j_1(t)=-j'_0(t)=\sin t/t^2-\cos t/t$，其中求导可在固定的有限区间内移入积分。由积分在零处直接计算 $j_0(0)=1,j_1(0)=0$，也可由上述式子的极限得到。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 题解。** 半径零时所有方向看到同一个随机量 $\delta(0)$。因为 $Y_{00}=1/\sqrt{4\pi}$，所以 $a_{00}=\sqrt{4\pi}\delta(0)$，对 $\ell>0$ 的系数全为零。故 $C_0(0,0)=4\pi\,\mathbb E|\delta(0)|^2$。在谱公式中同样看到这一点：$j_\ell(0)$ 由 $P_\ell$ 与常数的正交性给 $\mathbf1_{\{\ell=0\}}$。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 题解。** 任取 $k_*>0$，设 $r=\pi/(2k_*)$、$s=3\pi/(2k_*)$。此时 $j_0(k_*r)>0$ 但 $j_0(k_*s)<0$；连续性保证在 $k_*$ 附近的小正波数区间仍异号。取 $\mathcal P$ 为此区间的指示函数，(12.3) 的被积式在该区间严格负，其余为零，故 $C_0(r,s)<0$。它不违反自谱非负，因为这是两个不同窗的互谱。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 题解。** 径向核线性，所以差图角谱为
$$
C_\ell(W,W)+C_\ell(V,V)-2\operatorname{Re} C_\ell(W,V)
=\frac2\pi\int_0^\infty k^2\mathcal P(k)\,|J_\ell^W(k)-J_\ell^V(k)|^2\,dk.
$$
它恰为零，当且仅当两个核关于测度 $k^2\mathcal P(k)\,dk$ 几乎处处相等。原来的径向窗无须逐点相等：谱中没有的波数对这个角模态无贡献。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 题解。** 将 $C_\ell(r,r)$ 代入，把非负项的和移入积分。由平面波的 Parseval 公式，$\sum_\ell(2\ell+1)j_\ell(kr)^2=1$，所以结果是
$$
\frac1{2\pi^2}\int_0^\infty k^2\mathcal P(k)\,dk .
$$
这正是把 (12.1) 设 $x=y$ 并完成球坐标角积分后的点方差。壳半径的改变只重新分配不同角尺度的贡献，不会改变局部同一统计场的方差。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 题解。** $P_0=1$，积分给 $i_0(\kappa)=(e^\kappa-e^{-\kappa})/(2\kappa)=\sinh\kappa/\kappa$。故
$$
C_0(r,s)=4\pi\sigma^2 e^{-(r^2+s^2)/(2L_c^2)}\frac{\sinh\kappa}{\kappa}.
$$
当 $\kappa=0$，商用连续极限一，直接积分也给 $i_0(0)=1$。若一壳在原点，它在角度上恒定，其他角阶的互谱全为零。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 题解。** 式 (13.2) 给 $i_0=1+O(\kappa^2)$、$i_1=(\kappa/3)(1+O(\kappa^2))$、$i_2=(\kappa^2/15)(1+O(\kappa^2))$。两比值中的共同指数都消去，所以 $C_1/C_0\sim\kappa/3$、$C_2/C_0\sim\kappa^2/15$。一壳在原点则 $\kappa=0$，$i_\ell(0)=\mathbf1_{\{\ell=0\}}$，只剩单极互谱。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 题解。** 三个谱的 $\kappa$ 分别为 $rs/L_c^2,r^2/L_c^2,s^2/L_c^2$；第一者是其余两者的几何平均，因此标准化后 (13.5) 的 $1/\kappa$ 因子完全抵消。径向因子只在互谱中出现，等于 $e^{-d^2/2}$。角向指数相除后为
$$
\exp\!\left[\frac{\ell(\ell+1)L_c^2}{4}
                 \left(\frac1r-\frac1s\right)^2\right]\longrightarrow1 .
$$
这是因为 $\ell=O(r/L_c)$、$s-r=dL_c$ 且 $s/r\to1$，所以指数为 $O((L_c/r)^2)$。三个余项都趋零，故极限为 $e^{-d^2/2}$。归一化并没有消去两个壳的物理分离。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 题解。** 同壳的 $\kappa=(r/L_c)^2$，于是 $\ell/\sqrt\kappa\to t$。式 (13.4) 在分子给 $e^{-t^2/2}$、在零阶分母给一，公共因子消去，所以比值趋 $e^{-t^2/2}$。比值一半要求 $t^2/2=\log2$，即 $t=\sqrt{2\log2}$。这给出在角阶约 $\sqrt{2\log2}\,r/L_c$ 处的半功率尺度，是一个随壳持续变大的角阶。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 题解。** 由 $P_1(u)=u$，$i_1$ 正是 $i_0$ 对 $\kappa$ 的导数，故 $i_1=(\kappa\cosh\kappa-\sinh\kappa)/\kappa^2$。对 $\kappa>0$ 作比，
$$
\frac{i_1}{i_0}=\coth\kappa-\frac1\kappa
=1-\frac1\kappa+\frac{2}{e^{2\kappa}-1}
=1-\frac1\kappa+O(e^{-2\kappa}).
$$
这个固定低阶的修正只是 $1/\kappa$，并不与 $\ell$ 在 $\sqrt\kappa$ 尺度上出现的有限衰减矛盾。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解。** 记 $J=1+\epsilon\partial_3 q$。按可逆换元，
$$
\int_{\rm box}\delta_{\rm s,\epsilon}(\mathbf s)\,d^3\mathbf s
=\int_{\rm box}[(1+\epsilon d_{\rm g})-J]d^3\mathbf x
=\epsilon\int_{\rm box}(d_{\rm g}-\partial_3 q)\,d^3\mathbf x .
$$
周期使导数项积分零，假设又使第一项零。正密度本身的总数守恒与坐标 Jacobian 的积分等于盒体积，两者都在这条等式里。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解。** 只有 $s_3=x_3-(\epsilon f/k)\sin(kx_3)$ 改动，所以 $J=1-\epsilon f\cos(kx_3)$，$|\epsilon f|<1$ 足够保证严格正。精确关系为
$$
1+\delta_{\rm s,\epsilon}(\mathbf s)
=\frac{1+\epsilon b\cos(kx_3)}{1-\epsilon f\cos(kx_3)}.
$$
一阶展开并以 $x_3=s_3+O(\epsilon)$ 替换，得到 $\epsilon(b+f)\cos(ks_3)+O(\epsilon^2)$。正的密度波旁，$f>0$ 使 Jacobian 变小而不是变大。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解。** 取 $\mathbf U=(k_3,0,-k_1)\sin(\mathbf k\cdot\mathbf x)$，其散度为 $(k_1 k_3-k_3 k_1)\cos(\mathbf k\cdot\mathbf x)=0$，但 $\partial_3 q=-k_1k_3\cos(\mathbf k\cdot\mathbf x)/(aH)$ 非零。可以将这份场加到任何满足给定散度的场而不改连续性方程，却改变红移的 Jacobian。因此是「速度的非零 Fourier 系数平行于波矢」失效了，坐标数目守恒仍成立。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解。** $D_+\propto a$ 给 $f=1$。三个倍率 $b+f\mu^2$ 分别是 $2,\ 7/3,\ 3$。功率乘振幅倍率的平方，且假定同一波数的实空间功率与方向无关，故轴向功率与横向功率之比是 $3^2/2^2=9/4$。它不是振幅比 $3/2$。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解。** 坐标是平移 $\mathbf s=\mathbf x+\epsilon q_0\mathbf e_3$，Jacobian 恰为 $1$，因此 $\delta_{\rm s,\epsilon}(\mathbf s)=\delta_{\rm g,\epsilon}(\mathbf s-\epsilon q_0\mathbf e_3)$。Fourier 系数为 $e^{-i\epsilon q_0 k_3}\widehat{\delta_{\rm g,\epsilon}}(\mathbf k)$。共同平移可改变相位，但乘的因子绝对值为 $1$，模平方完全不变。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解。** 代入命题 15.1，$P_0/P_{\rm m}=83/15$、$P_2/P_{\rm m}=68/21$、$P_4/P_{\rm m}=8/35$。在 $\mu=1$ 三个 Legendre 值皆为一，故相加是 $(581+340+24)/105=9$。这正是 $(b+f)^2=9$。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解。** 两个谱分别为 $(b+f)^2P_{\rm m}$ 与 $b^2P_{\rm m}$。在 $b>0,f\ge0$ 时，取正平方根得
$$
\beta=\sqrt{P_{\rm s}(k,1)/P_{\rm s}(k,0)}-1.
$$
已知横向谱只是已知 $b^2P_{\rm m}$ 这一组合；任意缩放 $(b,f,P_{\rm m})\mapsto(cb,cf,c^{-2}P_{\rm m})$ 同时保持两个观测不变，故若无独立归一化就不能分别识别。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解。** 记谱为 $C_0+C_1 u+C_2 u^2$、$u=\mu^2$，给定读数依次为 $Y_0,Y_{1/2},Y_1$。唯一插值给
$$
C_0=Y_0,\qquad
C_2=2(Y_1-2Y_{1/2}+Y_0),\qquad
C_1=Y_1-Y_0-C_2 .
$$
由 15.1 节的展开，三个多极是 $C_0+C_1/3+C_2/5,\ 2C_1/3+4C_2/7,\ 8C_2/35$。若允许更高次项，例如添加 $u(u-\tfrac12)(u-1)$ 的任意倍，在三读数上完全看不出来，却会改变真实角谱的 Legendre 投影，所以该反解不再唯一。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解。** 当 $f=0$，只有 $P_0=b^2P_{\rm m}$，且 $j_0(t)=\sin(t)/t$，得到
$$
\xi_{\rm s}(r)=\frac{b^2}{2\pi^2}\int_0^\infty
k^2P_{\rm m}(k)\frac{\sin kr}{kr}\,dk .
$$
一般 $f$ 下，球 Bessel 的积分定义给 $j_0(0)=1$、$j_\ell(0)=0$ 对 $\ell>0$，后者来自 $L_\ell$ 对常数正交。各 $j_\ell$ 由其积分定义一致有界，且谱可积，故可用支配收敛；$r\to0$ 时只剩单极。零间距极限没有方向。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解。** $L_6(\mu)$ 的最高次项是 $(231/16)\mu^6$，而 $L_0,L_2,L_4$ 的次数更低。故 $\mu^6$ 展开中的第六阶系数恰为 $16/231$，所给额外项对 $P_6$ 的贡献是 $16 A(k)/231$。若可靠观测到非零的 $P_6$，仅靠本章的四次角谱不可能描述它；但测到该项并不能单独确定多出的效应是非线性速度、几何、窗口还是别的建模残差。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**习题 16.1 解。** 横向梯度就是 $p(\chi)$，和实际轨道无关，所以
$$
x_\varepsilon(s)=s\theta-2\varepsilon\int_0^s(s-\chi)p(\chi)\,d\chi .
$$
这正是 Born 轨道计算的答案，没有换轨误差。用透镜势也能看见：$\psi_s(\theta)=2\varepsilon\bigl[\int_0^s(s-\chi)p(\chi)\,d\chi\bigr]\cdot\theta/s$，对角坐标是线性的，所以 Hessian 为零、$\kappa=\gamma_1=\gamma_2=0$。像面上小图形整体平移而不变形。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**习题 16.2 解。** 令
$$
C_s=2\varepsilon\int_0^s\frac{\chi(s-\chi)}s b(\chi)\,d\chi\ge0 .
$$
代入势积分得 $\psi_s=C_s(3\theta_1^2+\theta_2^2)/2$，所以 Hessian 为 $\operatorname{diag}(3C_s,C_s)$，从而 $\kappa=2C_s,\gamma_1=C_s,\gamma_2=0$。源角对像角的两个倍率是 $1-3C_s,1-C_s$。当两者为正，取逆才得到像面上的长度倍数，因此若 $C_s>0$，$\theta_1$ 方向有更大的伸长 $1/(1-3C_s)$；若 $C_s=0$，两个方向等长。结论只用未截断区域里的 Born 导数。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**习题 16.3 解。** 写 $z=2\theta_1+\theta_2$。二阶偏导是 $\psi_{11}=-4A\cos z,\ \psi_{22}=-A\cos z,\ \psi_{12}=-2A\cos z$，所以
$$
\kappa=-\tfrac52 A\cos z,\qquad \gamma_1=-\tfrac32 A\cos z,\qquad
\gamma_2=-2A\cos z .
$$
非零模只有 $\pm(2,1)$，两模的 $c_{\mathbf k}=3/5,\ d_{\mathbf k}=4/5$ 都相同。用傅里叶线性组合，E 对应的余弦系数是 $-(3/5)(3A/2)-(4/5)(2A)=-5A/2$，B 对应 $(4/5)(3A/2)-(3/5)(2A)=0$。这核对了 E 就是会聚、B 消失。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**习题 16.4 解。** 取 $\gamma_1(\theta)=0,\ \gamma_2(\theta)=\cos\theta_1$。它们光滑且平均皆零。两个非零模 $\mathbf k=\pm(1,0)$ 上，$c_{\mathbf k}=1,\ d_{\mathbf k}=0$，故 B 系数等于 $\gamma_2$ 的系数 $1/2$。如果该剪切有周期势，$\widehat{\psi_{12}}=-k_1k_2\widehat\psi$ 在这两个模必须为零，因为 $k_2=0$，矛盾。失败位于明确的非零模；给会聚补上一个常数不能改变它。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**习题 16.5 解。** 原有局部行列式为 $(4/5)^2-(1/10)^2=63/100$；约化剪切为 $(1/8,0)$，故面积放大率为 $100/63$。新参数为
$$
\kappa_\lambda=\frac14+\frac34\frac15=\frac25,\qquad
\gamma_{\lambda,1}=\frac3{40},\qquad \gamma_{\lambda,2}=0 .
$$
将 $\gamma_{\lambda,1}$ 除以 $1-\kappa_\lambda=3/5$，仍得 $1/8$，形状读数相同。行列式乘 $(3/4)^2=9/16$，新放大率是 $1600/567$。因此若另外有能确定放大率的独立读数，就可区分这两份模型；约化剪切本身不能。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**习题 17.1 解。** 源比层前缘更近时读数为零；穿入层内后积分到 $s$；完全越过后积分到 $b$，故
$$
K(s)=
\begin{cases}
0,&s<a,\\
F(s-a)^2/2,&a\le s\le b,\\
F(b-a)s-F(b^2-a^2)/2,&s>b .
\end{cases}
$$
在 $a$ 两侧函数值与一阶导数都为零。在 $b$ 内段末值是 $F(b-a)^2/2$，外段代 $b$ 化简也是它，两侧导数同为 $F(b-a)$。因此只有二阶导数在边界跳变。对 $s>b$，$\kappa_s=F(b-a)-F(b^2-a^2)/(2s)$，在源距无限增大时趋向总层强度 $F(b-a)$（物理模型可用的最大源距有限时，这只是表达式的数学极限）。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**习题 17.2 解。** 记 $K_i=K(s_i)$。由于第一源还没越过第二层，$K_1=m_a(s_1-a)$。第二源对两层都有读数，所以
$$
m_a=\frac{K_1}{s_1-a},\qquad
m_b=\frac{K_2-(s_2-a)K_1/(s_1-a)}{s_2-b}.
$$
两分母按题设皆为正。若第一个源在 $a$ 之前，则它只报 $K_1=0$；第二个源只有一个线性组合 $(s_2-a)m_a+(s_2-b)m_b$。除非另给退化约束（例如两强度非负且该组合恰为零），不能据此唯一指定两强度。对两个正强度，沿保持线性组合的方向小幅改动仍能给出相同数据。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**习题 17.3 解。** 两个剖面的总强度都为 $2m$；一阶矩分别为 $2mc$ 和 $m(c-h)+m(c+h)=2mc$。所以在最后一层之后，两者都给 $K(s)=2m(s-c)$，再除以 $s$ 得相同会聚。$s=c$ 时，第一剖面刚到本层，$K_{\rm single}=0$；第二剖面只看到 $c-h$ 的一层，$K_{\rm double}=mh$。故双层的 $\kappa_c$ 比单层大 $mh/c$。这不是噪声效应；只在层外取源，两剖面就是严格不可辨的。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**习题 17.4 解。** Taylor 公式给 $f(s+u)=f(s)+uf'(s)+R(u)$，且 $|R(u)|\le Mu^2/2$。三角权对称，一阶项积分为零，并且
$$
\int_{-h}^h\frac{h-|u|}{h^2}u^2\,du
 =\frac{2}{h^2}\left(\frac{h\,h^3}{3}-\frac{h^4}{4}\right)
 =\frac{h^2}{6}.
$$
故偏差不超过 $Mh^2/12$，确定性的噪声界仍是 $4\delta/h^2$。令这两项相等，得可行的最优间距 $h=(48\delta/M)^{1/4}$；由均值不等式，最小上界为 $2\sqrt{M\delta/3}$。如果这个间距超出邻域，必须取可行上端而不是跨过模型适用的层边界。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**习题 17.5 解。** 整箱都在透镜后，故 $\kappa_s=M_0-M_1/s$。均匀平均给
$$
\overline\kappa=M_0-\frac{M_1}{2a}\log\frac{s_0+a}{s_0-a}.
$$
中心面只有 $\kappa_{s_0}=M_0-M_1/s_0$；若 $M_1>0$，因 $s\mapsto1/s$ 严格凸，箱平均严格较小。直接将 $\log(1+z)-\log(1-z)=2z+2z^3/3+O(z^5)$ 用到 $z=a/s_0$，得
$$
\overline\kappa-\kappa_{s_0}
=-\frac{M_1a^2}{3s_0^3}+O\!\left(\frac{|M_1|a^4}{s_0^5}\right).
$$
若 $M_1=0$，差恰为零。有限宽度的这个箱仍只看见两个矩；把箱读数当成单源面，还会额外引入上述系统偏差。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**18.1** 参数导数给
$$
 \dot R=\frac{A}{B}\frac{\sin\theta}{1-\cos\theta}.
$$
括号的商对 $\theta$ 求导，分子为 $\cos\theta(1-\cos\theta)-\sin^2\theta=-(1-\cos\theta)$。再除以 $dt/d\theta=B(1-\cos\theta)$，得到
$$
 \ddot R=-\frac{A}{B^2(1-\cos\theta)^2}=-\frac{GM}{R^2}.
$$
在 $\theta=\pi$ 时，半径 $2A$、速度零，而加速度 $-GM/(4A^2)$ 仍严格向内；球壳随即开始收缩，不是静力平衡。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**18.2** 停胀对应 $\theta=\pi$，因而
$$
 1+\delta_{\mathrm{NL}}=\frac92\frac{\pi^2}{2^3}=\frac{9\pi^2}{16},
 \qquad
 \delta_{\mathrm L}=\frac35\left(\frac{3\pi}{4}\right)^{2/3}.
$$
将 $\theta$ 改成 $2\pi$ 得线性塌缩阈值，二者相除为 $2^{2/3}$。也可直接由 $t_{\mathrm c}/t_{\mathrm{ta}}=2$ 及线性增长律 $t^{2/3}$ 得出。同一比较若用于真密度比，不会得到有限的比例。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**18.3** 写 $z=\theta^2$。将 $\theta-\sin\theta$ 除以 $\theta^3/6$，得 $1-z/20+z^2/840+O(z^3)$；将 $1-\cos\theta$ 除以 $\theta^2/2$，得 $1-z/12+z^2/360+O(z^3)$。把前者平方、后者取负三次幂然后相乘，常数已由 (18.3) 归一为一，得到
$$
 \delta_{\mathrm{NL}}=\frac{3}{20}z+\frac{37}{2800}z^2+O(z^3).
$$
对 (18.3) 第二行将第一种归一后的级数取 $2/3$ 次幂，得到
$$
 \delta_{\mathrm L}=\frac{3}{20}z-\frac1{200}z^2+O(z^3).
$$
差为 $51z^2/2800+O(z^3)$。又 $z=(20/3)\delta_{\mathrm L}+O(\delta_{\mathrm L}^2)$，代入平方项并化简 $51(20/3)^2/2800=17/21$，即得所求。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**18.4** 停胀球的密度比停胀背景是 $9\pi^2/16$。终态半径取停胀的一半，球内密度变成原来的 $8$ 倍；与同一个停胀背景相比，密度比就是 $9\pi^2/2$。若改为塌缩时刻背景，时间翻倍、背景密度再乘 $1/4$，所以密度比乘四，得到 $18\pi^2$。两个数的分子都是同一假定终态球的密度，只是分母取的是不同宇宙时刻。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**18.5** 固定 $M$ 时，$A$ 与 $|\mathcal E|^{-1}$ 成正比，所以 $R_{\mathrm{ta}}=2A$ 变为 $1/4$。$B$ 与 $A^{3/2}$ 成正比，因此 $t_{\mathrm c}=2\pi B$ 变为 $(1/4)^{3/2}=1/8$。改变负能量只改变参数半径与时标，$\theta=2\pi$ 处的线性阈值在 (18.3) 里与 $A,B$ 都无关，仍为 $\delta_{\mathrm c}$。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**19.1** 由 (19.1) 直接积分得 $S(K)=P_0K^3/(6\pi^2)$。壳 $[K,2K]$ 的方差是 $S(2K)-S(K)=(8-1)S(K)$，壳 $[2K,4K]$ 是 $S(4K)-S(2K)=(64-8)S(K)$。两增量协方差为零：用 (19.2) 展开四项，较小方差项两两抵消。联合高斯保证零协方差就是独立。若只知道谱而不知高斯，不能单凭零协方差作同一结论。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**19.2** 此时 $\delta_*/\sqrt s=1$，到该尺度已越障的分数是 $2[1-\Phi(1)]\approx0.3173$；末值在阈值之上的概率为 $1-\Phi(1)\approx0.1587$。第二个只看最后一次读数；第一个还包含早先跨过障碍、末值却已回到阈值以下的路径。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**19.3** 此时 $\gamma=1$，由 (19.5) 每个 $d\log M$ 区间的质量分数密度是
$$
 \frac{M^2n(M)}{\overline\mu_{\mathrm{com}}}
    =\frac{\nu}{\sqrt{2\pi}}e^{-\nu^2/2},
 \qquad \nu=\delta_*\sqrt{M/C}.
$$
关于 $\nu>0$ 求导，符号由 $1-\nu^2$ 决定；而 $\nu$ 随 $M$ 严格增加。最大值在 $\nu=1$，即 $M=C/\delta_*^2$ 取得。这里最大化的是质量分数密度，并不是每单位质量的团块数密度。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**19.4** 以 $I(\nu)=\int_\nu^\infty e^{-x^2/2}\,dx$ 记未归一尾积分。将被积函数写成 $x^{-1}x e^{-x^2/2}$ 分部积分，
$$
 I(\nu)=\frac{e^{-\nu^2/2}}{\nu}
           -\int_\nu^\infty x^{-2}e^{-x^2/2}\,dx.
$$
余项不超过 $\nu^{-2}I(\nu)$，故 $I(\nu)\sim e^{-\nu^2/2}/\nu$。由 (19.3)，越障分数为 $2I(\nu)/\sqrt{2\pi}$，于是
$$
 \mathbb P(\tau\le s)\sim
 \sqrt{\frac{2}{\pi}}\frac{\sqrt s}{\delta_*}
    \exp(-\delta_*^2/(2s))\qquad(s\downarrow0).
$$
末值单独越过阈值的高尾概率少一半，指数率完全相同。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**19.5** 所有可达尺度对应 $0\le s\le S_{\max}$，故沿 (19.4) 将质量分数积分，只积分首次通过密度到 $S_{\max}$。其值是
$$
 2\left[1-\Phi\left(\delta_* /\sqrt{S_{\max}}\right)\right]
     =2[1-\Phi(2)]\approx0.0455.
$$
其余质量路径在可用尺度范围内从未过线，没有被模型分配给单个团块。若强行将这一分数归一到一，就隐式改成“已过线条件下”的分布，把未过线的原事件从总体中抹掉。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**20.1 解。** 将 $a=s=1$ 代入 (20.3)，在 $x=0$ 时未越障概率为 $1-\exp(-2)$。在 $x=1/2$ 时，未越障概率为 $1-\exp(-1)$。由于 $\exp(-1)>\exp(-2)$，第二个条件概率更小。两种末值都低于障碍，但条件历史的存活概率不同。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**20.2 解。** 代入密度并积分，
$$
 \int_{-\infty}^1[\phi_4(x)-\phi_4(2-x)]\,dx
     =\Phi(1/2)-[1-\Phi(1/2)]=2\Phi(1/2)-1.
$$
全体高斯末值密度在障碍以下还包括此前到达过障碍而后来回落的轨道。这些路径已经归属于早先首次越障尺度，若将它们再次用 $g_{1-x}(u)$ 延拓，就会把「从当前时刻再到障碍」误计为第一次到达。因此正确的混合权重是已存活密度 $k_1(4,x)$，而非无条件末值密度。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**20.3 解。** 命题20.3 给 $\tau_2-\tau_1$ 独立于首次到达一的时刻，且服从从零首次到达高度 $2-1=1$ 的布朗时间律。于是
$$
 \mathbb P(\tau_2-\tau_1\le1)=2[1-\Phi(1)].
$$
由于这段时间独立于 $\tau_1$，条件于任何给定的早期停止时间资料，该概率（相应条件概率的常数版本）仍为 $2[1-\Phi(1)]$，并不变成与原停时有关的表达式。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**20.4 解。** 对 $x<a$，
$$
 \log g_{a-x}(u)=\log(a-x)-\tfrac12\log(2\pi)-\tfrac32\log u-\frac{(a-x)^2}{2u}.
$$
对 $x$ 求导得 $-1/(a-x)+(a-x)/u$。在 $x=0$ 处为
$$
 -1/a+a/u=\frac{a^2-u}{au}.
$$
因此若 $0<u<a^2$ 为正；$u=a^2$ 为零；$u>a^2$ 为负。早期首次到达密度随末值的小正偏移增加，而晚期某固定时间处的密度可下降。此结论比较给定存活情况下的一维条件时间密度，并非直接给出真实空间上的团块相关函数。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**20.5 解。** 记 $h=a-x>0$，则 (20.3) 写成 $1-\exp(-2ah/s)$。固定 $a,s$，对 $h\downarrow0$ 展开指数，
$$
 1-\exp(-2ah/s)=\frac{2a}{s}h+O(h^2).
$$
故存活条件概率趋于零，其一阶近似为 $2a(a-x)/s$。虽然限定 $x<a$ 并未直接观察到过线点，但靠近障碍的末值可能来自大量曾经越障而后返回的轨道。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**21.1 解。** 令 $b=0$，(21.2) 两项完全相同，给
$$
 \mathbb P(\tau_{a,0}\le s)=2\Phi(-a/\sqrt s)
                    =2[1-\Phi(a/\sqrt s)].
$$
在 (21.3) 中将 $a+bs$ 换成 $a$，密度变为
$$
 \frac a{\sqrt{2\pi}s^{3/2}}\exp(-a^2/(2s)),
$$
正是第十九章的固定障碍公式。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**21.2 解。** $a=2,b=1/2$ 时 $2ab=2$，所以最终有限越障概率为 $\exp(-2)$，从不越障的概率为 $1-\exp(-2)$。若改为 $b=-1/2<0$，由 (21.4) 最终越障概率为一，从不越障概率为零。两种条件的初始高度相同，但移动方向改变了能否最终越过的概率。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**21.3 解。** 对 $b>0$，有限首达事件概率为 $\exp(-2ab)$，因此条件密度为
$$
 \exp(2ab)\frac a{\sqrt{2\pi}s^{3/2}}
           \exp\left(-\frac{(a+bs)^2}{2s}\right)
 =\frac a{\sqrt{2\pi}s^{3/2}}
           \exp\left(-\frac{(a-bs)^2}{2s}\right)
 =g_{a,-b}(s).
$$
两份未归一化密度满足 $g_{a,b}(s)=\exp(-2ab)g_{a,-b}(s)$，其中下降障碍的首次密度积分为一，上升障碍的积分为 $\exp(-2ab)$。因此经过最终越障条件化后时间分布一样，但总体路径的越障概率不同。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**21.4 解。** 固定 $a,s>0$，密度的对数对 $b$ 的依赖仅在 $-(a+bs)^2/(2s)$ 中，故
$$
 \partial_b\log g_{a,b}(s)=-(a+bs).
$$
当 $b\ge0$，$a+bs>0$，所以固定 $s$ 的未归一化密度随 $b$ 严格减小。这与上升障碍的总体越障概率减小相一致。若另对最终越障的条件密度求导，还会出现归一化因子的导数，不能直接使用上述表达式。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**21.5 解。** 代入 (21.2) 得 $F_\tau(1)=\Phi(-2)+\exp(-2)/2$。最终有限首达总概率为 $\exp(-2)$，所以
$$
 \begin{aligned}
 \mathbb P(1<\tau<\infty)&=\exp(-2)-F_\tau(1)=\tfrac12\exp(-2)-\Phi(-2),\\
 \mathbb P(\tau=\infty)&=1-\exp(-2).
 \end{aligned}
$$
这两项与 $F_\tau(1)$ 的和恰为一，分别描述当前已越障、有限时间内还未越障但终将越过、以及永远不越过的三种情况。因此只把第一项的密度归一到一会丢弃另外两种情况的真实概率。

</div>

## 第二十二章　条件于轨道端点后，布朗桥会不会碰到线性障碍

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

障碍两端值是 $H(0)=2,H(2)=3$，因此间隙 $d_0=2-0=2,d_1=3-1=2$。桥段长度为二，故

$$
S=1-\exp(-2\cdot2\cdot2/2)=1-e^{-4},
$$

越障概率是 $e^{-4}$。两个采样点都在障碍下，并没有将这概率变成零。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

对 $a>0$，两个间隙均为 $a$，定理给出 $\mathbb P(M<a)=1-e^{-2a^2}$。因为这个式子对 $a>0$ 连续，令 $b\downarrow a$ 便得 $\mathbb P(M\le a)=1-e^{-2a^2}$，所以在正数 $a$ 处没有点质量。又 $M\ge0$，且当 $a\downarrow0$ 时上述概率趋零，故零点也没有质量。整个分布函数为

$$
F_M(a)=
\begin{cases}0,&a\le0,\\1-e^{-2a^2},&a>0.\end{cases}
$$

于是对正数 $a$，两个尾概率 $\mathbb P(M>a),\mathbb P(M\ge a)$ 均为 $e^{-2a^2}$。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

末端核可写成

$$
K(T;0,y)=\big[\phi_T(y)-e^{-2ab}\phi_T(y-2a)\big]\mathbf1_{\{y<a+bT\}}.
$$

对 $y<a+bT$ 积分得存活概率

$$
\Phi((a+bT)/\sqrt T)-e^{-2ab}\Phi((bT-a)/\sqrt T).
$$

以一减去此量并使用正态对称性，得到

$$
\mathbb P(\tau_{a,b}\le T)=\Phi((-a-bT)/\sqrt T)+e^{-2ab}\Phi((bT-a)/\sqrt T),
$$

与第二十一章首达时间分布一致。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

给定中点为零，每段长度一且两个间隙均为一，故每段存活概率为 $1-e^{-2}$。两个桥段在各端点固定后条件独立，全段存活概率为 $(1-e^{-2})^2$。若只固定起终点不固定中点，则直接用长度二的桥公式，存活概率为 $1-e^{-1}$。两值不同，因为固定中点为零消去了许多中点接近障碍甚至超过障碍的路径。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

由桥中点均值与方差，$X_1\sim\mathcal N(0,1/2)$。若中点为 $u<1$，两段之间的端点间隙顺序为 $1,1-u,1$，故每段存活概率为 $1-e^{-2(1-u)}$。若 $u\ge1$，存活概率为零。由条件期望得到

$$
S=\int_{-\infty}^1\frac{e^{-u^2}}{\sqrt\pi}
\left(1-e^{-2(1-u)}\right)^2du.
$$

由定理22.1 直接用于全长二的一段桥，或利用其末端核复合再除以自由密度，知该积分精确等于 $1-e^{-1}$。

</div>

## 第二十三章　分段线性障碍的核乘积与光滑边界的可计算夹界

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

端点间隙分别为 $1-0=1,3/2-1/2=1,5/4-1/4=1$，两段时间长度为一、二。条件于全部端点后桥段独立，故

$$
S=(1-e^{-2})(1-e^{-1}).
$$

曾越障概率是 $1-S=e^{-2}+e^{-1}-e^{-3}$。若只是逐个端点检查，它们全部在障碍下，无法得出这个非零结果。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

中点 $U\sim\mathcal N(0,1/2)$，障碍两端为二，中间为一。给定 $U=u<1$ 后，两段长度均为一，间隙排列为 $2,1-u,2$。所以

$$
S=\int_{-\infty}^1\frac{e^{-u^2}}{\sqrt\pi}
\left(1-e^{-4(1-u)}\right)^2du.
$$

常值一不高于该障碍，常值二不低于它。对总长度二的布朗桥，两个对应存活概率分别为 $1-e^{-1}$ 与 $1-e^{-4}$，故

$$
1-e^{-1}\le S\le1-e^{-4}.
$$

分段核积分进一步确定了在这两个界之间的实际值。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

$H''=2$，所以 $M=2$；网格最大步长为 $h=1/4$。线性误差界为 $Mh^2/8=2/(16\cdot8)=1/64$。设 $L_h$ 为节点插值，可用 $L_h-1/64$ 作为下界。由于 $H$ 本身凸，任何节点间弦都在曲线之上，所以 $L_h$ 已是上界，无须再提高 $1/64$。实际夹界为 $L_h-1/64\le H\le L_h$，两端均可由分段仿射核递推计算存活概率。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

用第二十一章的固定障碍公式，首次越障分布 $\Pr(\tau\le t)=2\Phi(-1/\sqrt t)$，故

$$
S_1=2\Phi(1)-1,\qquad S_2=2\Phi(1/\sqrt2)-1.
$$

区间 $(1,2]$ 的首达概率为 $S_1-S_2=2[\Phi(1)-\Phi(1/\sqrt2)]$。这是真正的时间段首达概率，而不是仅统计末端超过一的轨道概率。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

设第 $m$ 次网格为 $\{jT/2^m:0\le j\le2^m\}$，记所有端点严格低于 $H$ 的事件为 $A_m$。网格嵌套，故 $A_{m+1}\subseteq A_m$。若连续轨道有严格正的越障 $X_t-H(t)>0$，由连续性它在一个相对开时间区间内仍严格为正，而二进制网格之并在 $[0,T]$ 中稠密，于是足够细的网格必发现该越障。若轨道整个区间都严格低于障碍，则所有网格都通过检查。

唯一尚未区分的情形是 $\max(X_t-H(t))=0$；由引理23.3 其概率为零。因此 $\mathbf1_{A_m}$ 逐点几乎处处递减到连续存活的指示函数，概率也单调收敛到连续存活概率。对有限网格，连续存活事件包含于端点检查事件，故后者是上界。对仿射障碍，若端点间隙均为正且段长为正，定理22.1 仍给每段严格正的连续越障条件概率；因此有限端点检查无法精确代替桥校正。

</div>

## 第二十四章

[返回第二十四章习题](24_square_root_barriers_and_logarithmic_ou_time.md#习题)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**24.1 解。** 条件于 $X_t=x$，令 $D=X_{t+r}-x$。式 (24.2) 给
$$
 \mathbb E[D]=(e^{-r/2}-1)x=-rx/2+O_x(r^2),\quad
 \mathbb E[D^2]=1-e^{-r}+[(e^{-r/2}-1)x]^2=r+O_x(r^2).
$$
由于 $D$ 由一个 $O_x(r)$ 的常量和标准差 $O(\sqrt r)$ 的正态变量相加得到，$\mathbb E|D|^3=O_x(r^{3/2})$。对 $f(x+D)$ 作二次展开，余项的期望除以 $r$ 趋零；两个保留项除以 $r$ 分别给 $-xf'(x)/2$、$f''(x)/2$。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**24.2 解。** $\delta(S_0e^t)$ 的均值为零、方差为 $S_0e^t$，所以 $X_t\sim N(0,1)$。若 $s\le t$，原两个时刻的协方差为 $S_0e^s$，再除以两者的标准差之积得
$$
 \operatorname{Cov}(X_s,X_t)=e^{-(t-s)/2}.
$$
交换顺序得到 $e^{-|t-s|/2}$。这计算了未经路径筛选的高斯过程。尚未越障是对整个路径的条件；至少它要求 $X_t<a$，已经排除了原正态分布在 $a$ 上方的正质量。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**24.3 解。** 将 $t=\log 2$、$-x_0=1$ 代入 (24.6)，概率为 $2\Phi(1)-1$。更一般地，记 $r=S/S_0$，就有
$$
 2\Phi(1/\sqrt{r-1})-1=\sqrt{2/\pi}\,r^{-1/2}+O(r^{-3/2})
 \qquad(r\to\infty).
$$
这是先展开 $\Phi$ 在零处的值，再用 $(r-1)^{-1/2}=r^{-1/2}+O(r^{-3/2})$ 得到的。领先项里的 $r^{-1/2}$ 对应对数时间里的 $e^{-t/2}$。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**24.4 解。** 分子是 $\int_{-R}^{-R/2} e^{u^2/2}\,du$，分母是把它和 $\int_{-R/2}^0e^{u^2/2}\,du$ 相加。由于被积函数在负半轴严格递减，等长的左半区积分更大，所以先命中零的概率严格大于 $1/2$。这也与 $x<0$ 时漂移 $-x/2$ 向零的方向一致。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**24.5 解。** 记 $z=-x_0/\sqrt{e^t-1}>0$。正态转移给 $\mathbb P(X_t<0)=\Phi(z)$。未触零必然意味着末时仍在零下，因而所求交事件的概率是
$$
    \mathbb P(X_t<0)-\mathbb P(\tau_0>t)
        =\Phi(z)-[2\Phi(z)-1]=1-\Phi(z)>0 .
$$
这个差正是只数终点越过阈值与否会漏掉的回落路径。

</div>

## 第二十五章

[返回第二十五章习题](25_killed_ou_ground_state_and_persistence_exponents.md#习题)

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**25.1 解。** 由 $(\sqrt w)'=-(x/2)\sqrt w$ 得 $\sqrt w\, f'=\psi'+x\psi/2$。因此
$$
 Q_a(f)=\tfrac12\int_{I_a}[(\psi')^2+x\psi\psi'+x^2\psi^2/4]\,dx.
$$
平方的最后一项给 $x^2/8$；交叉项的积分是 $\tfrac14\int x(\psi^2)'dx=-\tfrac14\int\psi^2dx$，边项由紧支条件消失。两者相加正是 (25.4) 的势。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**25.2 解。** 高斯偶矩给 $\int_{-\infty}^0 x^2w(x)dx=1/2$，所以 $\varphi_0(x)=-\sqrt2\,x$。因为 $w'=-xw$，
$$
 b_0=\int_{-\infty}^0-\sqrt2\,xw(x)\,dx
    =\sqrt2\,w(0)=1/\sqrt\pi .
$$
故 $b_0\varphi_0(x)=\sqrt{2/\pi}(-x)$。这恰是 (24.6) 的参数 $z=(-x)/\sqrt{e^t-1}$ 趋零时，$e^{-t/2}$ 的系数。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**25.3 解。** $f'=2x$、$f''=2$，所以 $\mathcal L f=1-x^2=-f$，吸收算子的本征值是 $1$，只要该多项式满足相应区域的边界零值。它和导数在高斯权下平方可积；在 $a=\pm1$ 均有零迹，可作平滑截断和零迹逼近进入形式域，分部积分验证本征方程。在 $a=-1$ 的区间 $x<-1$ 上它严格正，故 $\lambda_0(-1)=1$。在 $a=1$ 的区间里它跨过内部零点 $-1$ 并变号，不可能是正的最低本征函数；也可用严格单调性得到 $\lambda_0(1)<\lambda_0(0)=1/2$。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**25.4 解。** 由 $-1<-1/2<0$ 及严格单调性，
$$
        \frac12=\lambda_0(0)<\lambda_0(-1/2)<\lambda_0(-1)=1.
$$
例如取两个模型共同许可的固定起点 $x<-1/2$。式 (25.6) 的系数均严格为正，而较低障碍的幂指数较大，因此其存活率除以零障碍的存活率趋零。无需知道这个指数的小数值。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**25.5 解。** 混合后的概率是 $\langle1,P_t^a1\rangle_{L^2(w)}/\Phi(a)$。把 $1$ 分为 $b_a\varphi_a+g$，其中 $g$ 与 $\varphi_a$ 正交。交叉项被正交与半群的不变子空间消掉，故
$$
 \mathbb P(\tau_a>t)=
   \frac{b_a^2}{\Phi(a)}e^{-t\lambda_0(a)}
     +O_a(e^{-t\lambda_1(a)}).
$$
余项由 $\|g\|^2_{L^2(w)}e^{-t\lambda_1(a)}$ 除以 $\Phi(a)>0$ 控制，不需令逐点误差对所有 $x$ 一致。前面的系数严格正，混合并没有把幂次抵消。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**解。** 令 $g=a'/a$。时间平方项展开为 $u'^2-g(u^2)'+g^2u^2$。时间积分的交叉项经分部积分给边界 $-\tfrac12\int d^3x\,[g u^2]_{\eta_1}^{\eta_2}$，内部剩 $\tfrac12g'u^2$ 的积分。$g'+g^2=a''/a$，质量项原先为 $-a^4 m^2(u/a)^2=-a^2m^2 u^2$，所以内部合成的系数为 $a''/a-a^2m^2$。固定端点作变分时可忽略该边界项。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**解。** 若 $u''=-Q(\eta)u$ 且 $Q$ 为实数，则 $(u\bar u'-u'\bar u)'=u\bar u''-u''\bar u=0$。正频极限 $u=e^{-ik\eta}/\sqrt{2k}$ 的导数是 $-iku$（用作初始条件时相应的导数也取此极限）。于是 $u\bar u'=i/2$、$u'\bar u=-i/2$，差为 $i$。取共轭就是交换两解，Wronskian 的符号随之取负，成为 $-i$。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**解。** 由 $1/a=-H\eta$，
$$
 \varphi_k=\frac{H}{\sqrt{2k}}e^{-ik\eta}
                          \left(-\eta+\frac{i}{k}\right)
     \longrightarrow\frac{iH}{\sqrt{2k^3}} .
$$
平方模中两项一实一虚，得 $H^2(1+k^2\eta^2)/(2k^3)$。乘径向计数因子 $k^3/(2\pi^2)$，在 $|k\eta|=1$ 时功率为 $2(H/(2\pi))^2$，长波极限为 $(H/(2\pi))^2$。两者相差一倍的功率，不是一倍的场振幅差。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**解。** 从 $k_0$ 到 $5k_0$ 的积分是
$$
  \left(\frac H{2\pi}\right)^2
           [\log5+12\eta^2 k_0^2].
$$
若固定 $k_0$ 后令 $\eta\uparrow0$，第二项消失。下一段 $5k_0$ 到 $25k_0$ 的对数宽度也是 $\log5$，所以长波极限给同一个 $(H/(2\pi))^2\log5$，虽两段的普通波数宽度不相同。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**解。** 对距 $r$ 的两点，用极轴沿它们的连线，角平均 $\tfrac12\int_{-1}^{1}e^{ikr\mu}\,d\mu=\sin(kr)/(kr)$。差方差等于两份自相关减两份交叉相关，因而为式 (26.5)。$k\to0$ 时 $\mathcal P_\varphi$ 有界，括号为 $(kr)^2/6+O(k^4r^4)$，结合 $dk/k$ 得 $O(k)\,dk$，可绝对积分。本论证固定高波数截断，不能用来保证积分上端收敛。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**解。** 因 $x=-k\eta$，可将 $\sqrt{-\eta}$ 按常数因子写作 $\sqrt x$。对 $\sqrt x\,y$ 求两次 $x$ 导数，除以 $\sqrt x$ 得 $y''+y'/x-y/(4x^2)$。模式方程中剩下 $1-(\nu^2-1/4)/x^2$，相加正好是 $y''+y'/x+(1-\nu^2/x^2)y=0$。大 $x$ 时 $H_\nu^{(1)}$ 的相位为 $x-\pi\nu/2-\pi/4$，要换成 $e^{ix}/\sqrt{2k}$，应乘 $\frac12\sqrt{-\pi\eta}\,e^{i(\pi\nu/2+\pi/4)}$。$H_\nu^{(2)}$ 带相反的振荡方向，以共轭前因子归一后匹配负频 $e^{ik\eta}/\sqrt{2k}$。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**解。** $m=H$ 时 $\nu=\sqrt5/2$，共同的波数与时间指数为 $3-\sqrt5$。若 $x=m^2/H^2\ll1$，则
$$
 3-2\nu=3-\sqrt{9-4x}=\frac{2x}{3}+O(x^2).
$$
在固定 $k$ 下，$\mathcal P_\varphi$ 的长波首项与 $|\eta|^{3-2\nu}$ 成正比，因此把 $|\eta|$ 减半后，首项乘 $2^{-(3-2\nu)}$。这一比率描述固定模式继续衰减，并不是把所比较的 $k$ 也减半。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**解。** $p=2$，所以 $\nu=5/2$、$\epsilon=1-1/2=1/2$。$\Gamma(5/2)=\frac32\Gamma(3/2)=3\sqrt\pi/4$。代入 (27.4)，得到
$$
 \mathcal P_\varphi(k,\eta)\sim
        \frac{4(9\pi/16)}{\pi^3 A^2}\,k^{-2}
       =\frac{9}{4\pi^2 A^2}\,k^{-2}.
$$
这是长波首项，时间幂已抵消，波数斜率则没有抵消。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**解。** 将 $\dot H=dH/dt$ 写成 $H'/a$，并用 $H=a'/a^2$，得到
$$
 -\frac{\dot H}{H^2}
 =-\frac1a\frac{a''/a^2-2a'^2/a^3}{a'^2/a^4}
 =2-\frac{aa''}{a'^2}.
$$
对 $a=A(-\eta)^{-p}$，导数给 $aa''/a'^2=(p+1)/p$，故 $\epsilon=1-1/p$、$p=1/(1-\epsilon)$。$\epsilon=1/20$ 时精确倾斜为 $-2/19$，一阶近似是 $-1/10$，精确值比近似多红 $1/190$（即两者之差 $-1/190$）。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**解。** 当 $\epsilon$ 为正的常数时，$z/a=\sqrt{2\epsilon}\,M_{\mathrm{Pl}}$ 与时间无关，$z''/z=a''/a$，所以在完全相同的早期条件下 $u_k$ 和 $v_k$ 解的是同一个方程。可是 $\zeta_k=v_k/z$，$\varphi_k=u_k/a$，故前者的功率为后者除以 $2\epsilon M_{\mathrm{Pl}}^2$。在 $\epsilon=0$ 时 $z=0$，无法通过 $v/z$ 定义曲率扰动，且正则化变量变换不再可逆。测试场的变换 $\varphi=u/a$ 仍有意义，二者不能混为一谈。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

偏振张量内积翻倍后，$M_{\rm Pl}^2a^2/8$ 乘二；要写成 $\widetilde z_T^2/2$，便取 $\widetilde z_T=aM_{\rm Pl}/\sqrt2$。同一归一模式 $\mu_{s,k}$ 下，$|\widetilde h_{s,k}|^2=2|\mu_{s,k}|^2/(a^2 M_{\rm Pl}^2)$，是原来分量振幅平方的一半。张量收缩却给每个偏振乘二，即 $2\sum_s|\widetilde h_{s,k}|^2=\sum_s|h_{s,k}|^2$，总功率不变。偏振基怎么定长度，不影响实张量场的方差。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

令 $g=b'/b$。时间项是 $(u'-gu)^2/2=(u')^2/2-g(u^2)'/2+g^2u^2/2$，交叉项贡献端点项 $-[gu^2]/2$（再沿空间积分）和体项 $g'u^2/2$。固定端点变分时可丢掉端点项。空间梯度因为 $b$ 只依赖时间，变为 $-|\nabla u|^2/2$；新质量项的系数是 $g'+g^2=b''/b$，方程写成 $u_k''+(k^2-b''/b)u_k=0$。若 $b\propto(-\eta)^{-p}$，则 $g=-p/\eta$，该系数为 $p(p+1)/\eta^2$。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

$p=5/4$，由 (28.3) 得 $n_s-1=n_t=-1/2$，故 $n_s=1/2$、$r=16/5$。若同一个 $n_t$ 直接乘 $-8$ 会得 $4$，而精确的关系还要乘 $1-\epsilon=4/5$。这项差值来自将 $1/(1-\epsilon)$ 作一阶近似，不是漏了哪一个张量偏振。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

$p=2$ 时 $\nu=5/2$、$\epsilon=1/2$，$\Gamma(5/2)=3\sqrt\pi/4$，故
$$
          F_2=\frac{16(9\pi/16)}{16\pi}=\frac9{16},
                  \qquad H_*^2=\frac{16}{A^2k^2}.
$$
式 (28.4) 得 $\mathcal P_T=18/(\pi^2 M_{\rm Pl}^2 A^2 k^2)$，$\mathcal P_\zeta=9/(4\pi^2 M_{\rm Pl}^2 A^2 k^2)$；比值为 $8=16\epsilon$。二者的 $k^{-2}$ 也可与 $2-2p=-2$ 对照。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

常数 $c_s$ 不改变 $z''/z$，但把规范方程的 $k^2$ 换成 $c_s^2 k^2$，早期解应归一到 $e^{-ic_sk\eta}/\sqrt{2c_s k}$。因此以 (27.2) 中的正频解计算，长波 $|v_k|^2$ 相对原来乘 $c_s^{-2\nu}$。又因 $z$ 缩成原来的 $1/c_s$，$|\zeta_k|^2$ 额外乘 $c_s^2$。每对数波段仍按物理 Fourier 标签 $k$ 乘 $k^3/(2\pi^2)$，不把这个几何因子也换成 $(c_s k)^3$。于是 $\mathcal P_\zeta$ 乘 $c_s^{2-2\nu}$，而总张量功率不变，新比值是 $r=16\epsilon c_s^{2\nu-2}=16\epsilon c_s^{2p-1}$。这里比较同一个 $k$ 的冻结振幅，不需要假设两种模式在同一时刻穿越相应尺度。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

将 $z^{-2}=A_z^{-2}(-\eta)^{-2s}$ 代入 (29.2)。用 $x=-\eta$，当 $s\ne1/2$ 时原函数为 $-A_z^{-2}(-\eta)^{1-2s}/(1-2s)$，当 $s=1/2$ 为 $-A_z^{-2}\log(-\eta)$；去掉常数和平凡乘数便是两类独立的第二支曲率模。$s=1/2$ 给对数；$s=-1$ 给衰减的 $(-\eta)^3$，$s=2$ 给增长的 $(-\eta)^{-3}$。后两个都满足 $s(s-1)=2$，因此规范模式的势相同。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

$\eta_2$ 处 $z_2=z_1e^{-2N}$，随后
$$
   \int_{\eta_2}^{0}z^{-2}\,d\eta
       =\int_{\eta_2}^0 z_2^{-2}(\eta/\eta_2)^2\,d\eta
       =\frac{|\eta_2|}{3z_2^2}
       =\frac{|\eta_1|}{3z_1^2}e^{3N}.
$$
拼接时 $\zeta,J$ 都连续；这里 $k=0$，所以两段中 $J=J_1$。加上 (29.3) 给 $\zeta(0^-)=\zeta_1+J_1|\eta_1|(2e^{3N}-1)/(3z_1^2)$。后一段里它趋于一个常数，不过该常数不是前一段开始时的 $\zeta_1$。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

零波数解为 $\zeta^{(0)}=1$。记 (29.5) 的双重积分算子为 $K$，则 $K1(\eta_b)=\Xi$ 且 $\|K\|\le\Xi$。所以 $\zeta_k-1=-k^2K1-k^2K(\zeta_k-1)$。用 (29.4) 给第二项估界，得
$$
   \left|\zeta_k(\eta_b)-1+k^2\Xi\right|
                  \le\frac{k^4\Xi^2}{1-k^2\Xi}\qquad(k^2\Xi<1).
$$
常数模不是有限波数下的精确解：即使初始动量为零，梯度项也会先产生一个动量，再改变曲率。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

在这段里 $z(w)^2/z(s)^2=(w/s)^4$，所以先积 $w$ 得 $(s^5-\eta_1^5)/(5s^4)$，再积 $s$ 给
$$
       \Xi=|\eta_1|^2
             \left(\frac{e^{3N}-1}{15}-\frac{1-e^{-2N}}{10}\right).
$$
非负性已经由原来的正值积分保证。$N$ 较大时，$\Xi\sim |\eta_1|^2e^{3N}/15$，所以即使 $k|\eta_1|$ 小，只要增长段足够久，$k^2\Xi$ 仍可不小。这个判据是控制误差的充分条件；当它失败时，须重新估计或直接解模式方程，而不是用这条界断言近似必然很差。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

写 $[f]=f(\eta_2^+)-f(\eta_2^-)$。$v=z\zeta$ 连续；因为 $z$ 连续且 $J=z^2\zeta'$ 连续，$\zeta'$ 在两侧的极限相同，所以
$$
       [v']=[z']\,\zeta(\eta_2)=\frac{[z']}{z_2}\,v(\eta_2).
$$
前段 $z'/z=2/\eta$，后段 $z'/z=-1/\eta$，故这里 $[v']=-3v(\eta_2)/\eta_2$。若把 $v''-(z''/z)v+k^2v=0$ 当作分布方程，$z''/z$ 在接点也有系数为 $[z']/z_2$ 的 Dirac 项；积分给的是同一道跳跃关系。

</div>

## 第三十章

[返回第三十章](30_sachs_wolfe_thin_shell_and_scale_invariant_plateau.md#习题)

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

三维谱测度带 $(2\pi)^{-3}$，球面平面波系数每边给一个 $4\pi$，波数方向积分再由正交归一的球谐变成 Kronecker 项。因此纯几何系数是 $(4\pi)^2/(2\pi)^3=2/\pi$，径向测度为 $k^2dk$。每边的温度转移再给 $1/5$，同时 $k^2 P_{\mathcal R}\,dk=2\pi^2\mathcal P_{\mathcal R}\,dk/k$，合并便是 $4\pi/25$。若把无量纲谱错放进第一式而不补 $k^{-3}$，会把正确的 $dk/k$ 换成 $k^2dk$；即使最后把常数调回来，也改不回各波数区间的相对贡献。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

$B_0=-\tfrac12[j_0(x)^2]_0^\infty=\tfrac12$。由 $B_{\ell-1}=(\ell+1)I_\ell$，$I_1=B_0/2=1/4$。再用 $B_1=I_1$、$I_2=B_1/3$ 得 $I_2=1/12$。在 $\ell=0$ 时 $j_0(x)\to1$，于是 $I_0$ 在零点像 $\int dx/x$ 一样发散。导数式里的 $\ell I_\ell$ 关系只在 $\ell\ge1$ 展开，不能拿 $0\cdot\infty$ 当成一个有限的递推起点。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

在 $x$ 小时，$j_\ell^2/x\le C_\ell x^{2\ell-1}$，积分到 $\epsilon$ 给 $O_\ell(\epsilon^{2\ell})$；在 $x$ 大时 $j_\ell^2/x\le C_\ell x^{-3}$，从 $X$ 往无穷积给 $O_\ell(X^{-2})$。若物理波数截断为 $k_{\min},k_{\max}$，则分别取 $\epsilon=k_{\min}\chi_*$、$X=k_{\max}\chi_*$，并乘回 $4\pi A_s/25$。这里的小常数与 $\ell$ 有关，不给出角阶和截断同时变化时的一致误差。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

令 $x=k\chi_*$，则
$$
 C_\ell=\frac{4\pi A_s}{25}(k_*\chi_*)^{-\alpha}
                \int_0^\infty x^{\alpha-1}j_\ell(x)^2\,dx .
$$
零端 $j_\ell(x)=x^\ell/(2\ell+1)!!+O_\ell(x^{\ell+2})$，故当且仅当 $\alpha>-2\ell$ 才在零端收敛。高端的上界给 $\alpha<2$ 足以收敛。为证必要性，用 $j_\ell(x)=x^{-1}\sin(x-\ell\pi/2)+O_\ell(x^{-2})$：每个充分靠后的周期里，有长度固定的子区间满足 $|\sin(x-\ell\pi/2)|\ge1/2$，此时 $|j_\ell(x)|\ge1/(4x)$。在这些子区间上的下界和与 $\sum_{n\ge1} n^{\alpha-3}$ 同阶，$\alpha\ge2$ 时发散。故范围是 $-2\ell<\alpha<2$，在该范围内 $\chi_*$ 只通过 $(k_*\chi_*)^{-\alpha}$ 进入。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

球谐加法式给每个方向同样的部分方差
$$
 \sum_{\ell=1}^N\frac{2\ell+1}{4\pi}C_\ell
 =\frac{A_s}{50}\sum_{\ell=1}^N
           \left(\frac1\ell+\frac1{\ell+1}\right)
 =\frac{A_s}{25}\log N+O(1).
$$
当 $N$ 趋于无穷时仍发散。单个固定模式的方差有限，与无限多模式的加权方差和有限是不同条件；删去单极只修复了低波数的那一个角模式，不会修复无限高角阶的累积。

</div>

## 第三十一章

[返回第三十一章](31_scale_invariant_two_shell_cross_spectrum_and_radial_window.md#习题)

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

以 $y$ 为换元自变量，原差为
$$
 \int_{M d_*}^{2M d_*}j_0(y)\frac{dy}{y}
     -\int_{\epsilon d_*}^{2\epsilon d_*}j_0(y)\frac{dy}{y}.
$$
第一段由 $|j_0(y)|\le1/y$ 趋零，第二段中的 $j_0(y)\to1$，故带负号的极限为 $-\log2$。参考项与角变量无关；$P_\ell$ 在 $\ell\ge1$ 与常数正交，正好把它消去。这不需要为发散的原始单极另指定一个方差。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

取 $\ell=1$ 用正核的 $z$ 形式，$\mathcal B_1=\frac18\int_{-1}^1(1-u^2)/(z-u)\,du$。分子除法给 $(1-u^2)/(z-u)=z+u+(1-z^2)/(z-u)$，所以
$$
 \mathcal B_1=\frac z4+\frac{1-z^2}{8}\log\!\left(\frac{z+1}{z-1}\right).
$$
$z\to\infty$ 时，$\log[(z+1)/(z-1)]=2/z+2/(3z^3)+O(z^{-5})$，故 $\mathcal B_1\sim1/(6z)\sim t/3$。$z\downarrow1$ 时，第二项是趋零因子乘对数发散，极限为 $0$，从而 $\mathcal B_1\to1/4$。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

(31.5) 乘 $2\ell(\ell+1)$ 后给 $R_\ell(t)\sim [\sqrt{\pi(1-t^2)}/2]\sqrt\ell\,t^\ell$，所以相邻阶比值趋于 $t$。直接从正核看，其括号内比值不大于 $t$，故 $\mathcal B_\ell(t)\le t^\ell/(2\ell)$，即 $R_\ell(t)\le(\ell+1)t^\ell$。这个上界不需要先取 $\ell$ 大，也不说明它在小 $\ell$ 时比 $R_\ell\le1$ 更紧。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

前两条路径的 $a_\ell=\ell(1-t_\ell)$ 分别趋于 $0,b$，所以 $R_\ell$ 分别趋于 $1,b K_1(b)$。第三条路径 $a_\ell=b\sqrt\ell$，在 (31.6) 的换元下，括号分母等于 $1+b^2/(2t_\ell v)$。对固定 $v>0$ 它趋于大于 $1$ 的数，而分子不超过 $1$，所以整个 $\ell$ 次幂趋于零；仍使用 $e^{-v/2}$ 支配，故 $R_\ell\to0$。不能简单把第三种情形中的无穷参数代进只对有限 $a$ 证明的联合极限。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

加窗后互谱是
$$
 \frac{4\pi A_s}{25}\int W_1(r)W_2(s)\,
      \mathcal B_\ell\!\left(\frac{\min(r,s)}{\max(r,s)}\right)\,dr\,ds .
$$
可先按截断交换积分，再用 $r,s$ 有统一正下界和有限上界时，两端球 Bessel 核一致可积，取去截断极限。核在给定支撑上严格正，两窗都是积分为一的非负权，故互谱严格正。若允许有符号权，可令一个窗为近壳 $W_{\rm near}$，另一个为 $(1+M)W_{\rm far}-MW_{\rm near}$，两者仍归一化。选两个足够窄且半径不同的正窗，连续性和 $R_\ell(t)<1$ 保证近壳自谱大于近、远互谱；逐渐增大 $M$，所求互谱就会变成负值。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

由 (32.3)，相对标准差为 $\sqrt{2/(2\ell+1)}$。取 $\ell=2$ 为 $\sqrt{2/5}\approx0.63246$，取 $\ell=50$ 为 $\sqrt{2/101}\approx0.14072$。实场若使用通常的复球谐基，其复系数满足 $a_{\ell,-m}=(-1)^m\overline{a_{\ell m}}$，并且 $m=0$ 的系数为实数。因此 $m>0$ 对应两种实自由度而不是正负 $m$ 各两个；连同 $m=0$，总共是 $2\ell+1$ 个相互独立的实高斯模式。在实正交基中这个计数更加直接。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

令 $n=2\ell+1$。给定系数 $a_m$ 的对数似然为
$$
 \log L(C)=-\frac n2\log(2\pi C)-\frac1{2C}\sum_m a_m^2.
$$
所以
$$
 \partial_C\log L=-\frac{n}{2C}+\frac{\sum_m a_m^2}{2C^2},\qquad
 \partial_C^2\log L=\frac n{2C^2}-\frac{\sum_m a_m^2}{C^3}.
$$
使用 $\mathbb E\sum_m a_m^2=nC$，Fisher 信息为 $I(C)=-\mathbb E\partial_C^2\log L=n/(2C^2)$。正态密度的支持不依参数，且对 $C$ 的局部导数可积分，故通常的单参数无偏估计 Cramér–Rao 不等式适用（也可对估计量与似然得分的协方差用 Cauchy–Schwarz 推得）。$\widehat C=\sum a_m^2/n$ 无偏，其方差 $2C^2/n$ 恰等于 $I(C)^{-1}$。因此在这个高斯、无噪、已知零均值的固定角阶模型中，它达到了单参数无偏估计的信息界。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

把 $n=2\ell+1$ 及 $C^{11}=A,C^{22}=B,C^{12}=C^{21}=D$ 代入 (32.5)，得到
$$
 \begin{aligned}
 \operatorname{Cov}(\widehat C^{11},\widehat C^{22})&=2D^2/n,\\
 \operatorname{Cov}(\widehat C^{11},\widehat C^{12})&=2AD/n,\\
 \operatorname{Cov}(\widehat C^{22},\widehat C^{12})&=2BD/n.
 \end{aligned}
$$
若 $D=0$，三项都为零；在联合高斯情况下两个原始场的该角阶系数集合还相互独立。若 $D<0$，半正定性保证 $A,B>0$，所以两个自谱估计量的协方差仍严格正，但各自与互谱估计量的协方差严格负。原始共相关为负不意味着平方量的相关变负。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

此时 $C^{11}=C^{22}=C+N$、$C^{12}=C$。由 (32.5)，互谱估计量方差为 $[(C+N)^2+C^2]/n$。使用单张图的自谱再减去已知噪声 $N$，常数不影响方差，故方差为 $2(C+N)^2/n$，比互谱多 $[(C+N)^2-C^2]/n=(2CN+N^2)/n>0$。

若用两张图平均，系数 $\frac12(A_m+B_m)=X_m+(N_{1,m}+N_{2,m})/2$ 的总方差为 $C+N/2$。对其自谱减去已知的 $N/2$ 后无偏，方差为 $2(C+N/2)^2/n$。它比互谱估计量方差少 $N^2/(2n)$；但该方法依赖准确知道平均图的噪声偏差，而互谱的无偏性在题设下不要求减去噪声自谱。三种方差在 $N\to0$ 时都趋于 $2C^2/n$，因为都查看同一片天空。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

条件于 $X$，由 (32.7)，误差的条件二阶矩为 $\sigma^2/\|X\|^2$，所以无条件二阶矩（允许无穷）为
$$
 \sigma^2 C_X^{-1}\mathbb E[(\chi_n^2)^{-1}].
$$
卡方密度在零附近等价于正常数乘 $x^{n/2-1}$，乘 $1/x$ 后为 $x^{n/2-2}$。零附近积分有限当且仅当 $n/2-2>-1$，即 $n>2$。因此 $n\le2$ 时误差二阶矩无穷大。它来自极少数分母 $\sum X_m^2$ 接近零的实现；分母几乎必然正不足以保证可积倒数。若 $\sigma^2=0$，$\xi$ 恒为零而 $\widehat b=b$，误差平方恒为零，不能用不定形式 $0\times\infty$ 来推断无穷大方差。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

对原始带宽内的角阶，实球谐正交性使 $b_{\ell m}=d a_{\ell m}$，因此 $\widetilde C_\ell=d^2\widehat C_\ell$。由定理 32.1，
$$
 \mathbb E\widetilde C_\ell=d^2C_\ell,\qquad
 \operatorname{Var}(\widetilde C_\ell)=\frac{2d^4 C_\ell^2}{2\ell+1}.
$$
因 $d\ne0$，除以 $d^2$ 恰好恢复原先的全空随机估计量，其方差 $2C_\ell^2/(2\ell+1)$ 完全相同。常量权重没有破坏任何模式，也没有混合不同角阶。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

因为 $w$ 有界，$wY_{\ell m}\in L^2(S^2)$。实球谐是完整正交基，由 Parseval 定理
$$
 \sum_{j\ge0}\sum_{n=-j}^j
   \left|\int wY_{\ell m}Y_{jn}\,d\Omega\right|^2
 =\int w^2Y_{\ell m}^2\,d\Omega .
$$
对 $m$ 求和再除以 $2\ell+1$，由同一角阶平方和恒等式得到 $\sum_{j\ge0}M_{\ell j}=(4\pi)^{-1}\int w^2\,d\Omega$。对所有 $j$ 的求和都是窗口乘有限的角模函数的平方可积展开，不涉及某个无限白谱天空本身。若确实让所有 $C_j$ 等于同一个非零常数且带宽趋于无穷，预期的全空 $L^2$ 范数平方 $\sum_j(2j+1)C_j$ 会发散。本题恒等式在白谱场是否具有有限方差之外独立成立。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

将理论谱代入 (33.7)，知
$$
 \mathbb E\widetilde C_0=\epsilon^2 C/3,\qquad
 \mathbb E\widetilde C_1=C,\qquad
 \mathbb E\widetilde C_2=2\epsilon^2 C/15.
$$
由 (33.8) 第二式取 $\ell=0$，得
$$
 \operatorname{Cov}(\widetilde C_0,\widetilde C_2)
 =\frac{8\epsilon^4 C^2}{225}.
$$
直接检查 (33.6)，新天空只含 $\ell=1$ 的原始系数及其通过 $\cos\theta$ 移到 $\ell=0,2$ 的部分，所以 $\ell\ge3$ 的所有加权系数恒为零。此例中即使原本单极和四极都为零，加权后它们也可能非零，而且功率估计相互相关。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

对合法的 $m$，由 (33.6)，$b_{\ell m}$ 是三个相互独立的中心高斯系数的线性组合（非法的低角阶项为零），其方差为
$$
 v_m=C\{1+\epsilon^2[A_{\ell,m}^2+A_{\ell+1,m}^2]\}.
$$
同一个输出角阶中不同的 $m$ 依赖不同的原始方位索引集合，因此仍相互独立。每个平方的方差为 $2v_m^2$，故
$$
 \operatorname{Var}(\widetilde C_\ell)=
 \frac{2C^2}{(2\ell+1)^2}\sum_{m=-\ell}^\ell
 [1+\epsilon^2(A_{\ell,m}^2+A_{\ell+1,m}^2)]^2 .
$$
将 $\epsilon=0$ 后，求和等于 $2\ell+1$，回到 $2C^2/(2\ell+1)$。尽管此例中平均伪谱只有一个共同因子 $(1+\epsilon^2/3)$，平方和的方差还取决于各 $m$ 的权重是否相同，因此不能仅凭平均值就得到方差的正确修正。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

若 $M$ 列满秩，$M^{\mathsf T}M$ 正定可逆，取左逆 $R=(M^{\mathsf T}M)^{-1}M^{\mathsf T}$。则 $\widehat{\boldsymbol C}=R\widetilde{\boldsymbol C}$ 满足 $\mathbb E\widehat{\boldsymbol C}=RM\boldsymbol C=\boldsymbol C$，并有
$$
 \operatorname{Cov}(\widehat{\boldsymbol C})
 =R\,\operatorname{Cov}(\widetilde{\boldsymbol C})\,R^{\mathsf T}.
$$
若 $M$ 很接近列秩不足，左逆可能放大原本的小方差，所以无偏性不等于估计稳定。

若 $M$ 不列满秩，存在非零向量 $v$ 使 $Mv=0$。取每个分量充分大的正向量 $C_0$，使 $C_0$ 与 $C_0+v$ 都非负。它们的理论伪谱均值完全一样；任何固定的线性恢复器 $R$ 对这两个均值的输出也一样，不可能分别恢复两个不同的输入谱。这证明了不可能存在对全部非负输入谱都无偏的线性恢复器。它不否认改变观测集合、使用额外统计量，或对输入谱作先验限制可能恢复部分信息。

</div>

## 第34章　角谱的大角阶尾部，怎样决定天空随机场在小角度上的起伏

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

$\sum_{\ell\ge1}(2\ell+1)\ell^{-3}$ 与 $\sum\ell^{-2}$ 同阶收敛，故固定方向方差有限。$\beta=3$，由 (34.6) 得 $D(\theta)\asymp\theta$。加入任何有限 $C_0\ge0$ 给方差增加 $C_0/(4\pi)$，仍然有限；零阶随机项在两点差中抵消，所以 $D(\theta)$ 完全不变。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

(34.3) 给 $K(\theta)=3A\cos\theta/(4\pi)$，故 $D(\theta)=3A(1-\cos\theta)/(2\pi)$。由于 $1-\cos\theta\sim\theta^2/2$，$D(\theta)/\theta^2\to3A/(4\pi)$。代入 (34.8) 也给 $3A\cdot2/(8\pi)=3A/(4\pi)$。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

由临界阶的 (34.6)，存在常数 $a,b>0$ 使小 $\theta$ 时
$a\log(1/\theta)\le D(\theta)/\theta^2\le b\log(1/\theta)$，所以比值趋无穷；另一方面 $D(\theta)\le b\theta^2\log(1/\theta)\to0$。后者即两点趋近时的均方连续性，与有限方差的协方差连续性相符；前者说明平方律不成立，是更强的正则性问题。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

由 Legendre 多项式的奇偶性，$P_\ell(-1)=(-1)^\ell$。仅有偶数阶时 (34.4) 在 $\theta=\pi$ 的所有项为零，因此增量方差零。仅有奇数阶时，(34.3) 得 $K(\pi)=-K(0)$。若非零，这表示对跖点具有完全负相关（零均值时其和的方差为零）。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

由独立系数和球谐加法公式的对角形式，
$\mathbb E|X(\boldsymbol n)-X_L(\boldsymbol n)|^2=(4\pi)^{-1}\sum_{\ell>L}(2\ell+1)C_\ell$。因 $C_\ell\asymp\ell^{-\beta}$ 且 $\beta>2$，积分比较得该尾量 $\asymp L^{2-\beta}$。方向无关因为 $\sum_mY_{\ell m}(\boldsymbol n)^2=(2\ell+1)/(4\pi)$ 是常数。

</div>

## 第35章　天空图看起来平滑，是否意味着每次实现都具有同样阶数的导数

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

$\beta=5$，所以几乎必然 $X\in H^s$ 当 $s<3/2$，而 $s\ge 3/2$ 时几乎必然不属于。命题 35.3 给所有 $0<\gamma<1$ 的 Hölder 修改，没有由此推出一阶经典路径导数必然存在。因为 $\sum(2\ell+1)\ell(\ell+1)\ell^{-5}$ 与 $\sum\ell^{-2}$ 同阶收敛，定理 35.4 给均方一阶方向导数存在。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

$\beta=4$ 对应临界 $(\beta-2)/2=1$，定理 35.2（其共同比值收敛事件）给几乎必然对全部 $0\le s<1$ 属于 $H^s$，但不属 $H^1$。命题 35.3 给任意固定 $0<\gamma<1$ 的 Hölder 连续修改（例如 $\gamma=1/2$），故仍有连续修改；$H^1$ 正则性与连续性并非同义。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

(35.5) 自然成立（仅一个有限角阶）。方向导数的方差为 $(2\cdot2+1)A\cdot2(2+1)/(8\pi)=15A/(4\pi)$。该式没有依赖基点或切向，原因是固定点处方向导数平方和为梯度平方和的一半，且球谐加法公式使后者常数化。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

$\beta=3$ 的界给 $\min(1,(\beta-2)/2)=1/2$。取 $\alpha=5/12$（介于 $1/3$ 与 $1/2$），再取 $p=36$，则 $p(\alpha-\gamma)=36(5/12-1/3)=3>2$。由高斯增量矩 $\mathbb E|\Delta X|^p\le C\theta^{p\alpha}$，二维 Kolmogorov 定理给所需的 $1/3$-Hölder 修改。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

有限角阶 $L$ 上，
$$
 \operatorname{Cov}(X_L(\boldsymbol n_0),\partial_{\boldsymbol e}X_L(\boldsymbol n_0))
 =\sum_{\ell=0}^L C_\ell\sum_m Y_{\ell m}(\boldsymbol n_0)\partial_{\boldsymbol e}Y_{\ell m}(\boldsymbol n_0).
$$
角阶内的和是 $\frac12\partial_{\boldsymbol e} \sum_mY_{\ell m}^2=0$，因为加法公式对角和为常数。由 (34.2)、(35.5) 和定理 35.4，两个变量族各自在概率空间的 $L^2$ 中收敛，Cauchy 不等式保证协方差随之收敛，故极限协方差仍零。两变量共同高斯，因为它们是高斯有限展开的 $L^2$ 极限；共同高斯且协方差为零，故独立（退化零方差也成立）。

</div>

## 第36章　随机天空图上的等值线平均有多长，能否仅从角谱算出来

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

$\ell=3$ 时 $w/v=\ell(\ell+1)/2=6$。由 (36.5)，单位标准化水平处平均长度为 $2\pi\sqrt6\,e^{-1/2}$，零水平为 $2\pi\sqrt6$，前者恰为后者的 $e^{-1/2}$ 倍。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

设 $C_0=C_1=c$。$v=(1+3)c/(4\pi)=c/\pi$，$w=3\cdot2c/(8\pi)=3c/(4\pi)$，所以 $w/v=3/4$，零水平期望长度 $2\pi\sqrt{3/4}=\sqrt3\pi$。随机常数增加点值方差却不增加方向导数方差，因此相对于梯度变化，阈值可能被平移得更难穿越，平均长度缩短；若没有随机常数，纯一阶场长度恒 $2\pi$。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

$Y'$ 密度 $(2\pi w)^{-1/2}e^{-x^2/(2w)}$，故 $\mathbb E|Y'|=2(2\pi w)^{-1/2}\int_0^\infty x e^{-x^2/(2w)}dx=2w/\sqrt{2\pi w}=\sqrt{2w/\pi}$。代入定理36.3 的穿越计算，期望为 $2\sqrt{w/v}e^{-u^2/(2v)}$。$w,v>0$，指数随非负变量 $|u|$ 严格递减，所以平均穿越次数严格减小。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

纬圈参数为 $(\sqrt{1-c^2}\cos s,\sqrt{1-c^2}\sin s,c)$，故长度 $2\pi\sqrt{1-c^2}$。大圆法向 $n=(n_1,n_2,n_3)$ 产生的交点方程为 $\sqrt{1-c^2}(n_1\cos s+n_2\sin s)=-cn_3$。有两个横截根当且仅当 $(1-c^2)(1-n_3^2)>c^2n_3^2$，即 $|n_3|<\sqrt{1-c^2}$；反向不等式时零根，等号是零面积例外。因球面上 $n_3$ 的归一化面积分布在 $[-1,1]$ 均匀，积分为 $4\pi\cdot2\sqrt{1-c^2}=8\pi\sqrt{1-c^2}$，乘 $1/4$ 即长度。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

只有 $C_0>0$ 时，每个样本在球面上是随机常数，$w=0$，梯度恒零，共同点值梯度的三维密度不存在；同样，大圆限制的导数方差零，非退化二维穿越证明无法直接应用。不过给定阈值 $u$ 固定，连续的非退化正态常数以概率零恰等于它，故几乎必然等值集为空，长度零。若偶然相等，等值集是整个球面，并非一维曲线。

</div>

## 第37章　超过一个温度阈值的球面面积，除了平均值还能求出哪些涨落

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

$A_a-A_b=(4\pi)^{-1}\int{\bf1}_{a<Z(n)\le b}d\sigma(n)$。由 Fubini 及单点标准正态性，期望为 $Q(a)-Q(b)=\int_a^b\varphi(z)dz$，等于单个标准正态值落在 $(a,b]$ 的概率。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

由 (37.7)，$b_1=1/4$，$b_2=(1/4)^2+(3/4)^2/5=1/16+9/80=7/40$。在 $a=1$，(37.8) 给 $\operatorname{Var}(A_1)\ge\varphi(1)^2(1/4+7/80)=(27/80)e^{-1}/(2\pi)=27/(160\pi e)$。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

三阶球谐为奇函数，于是 $Z(-n)=-Z(n)$，概率一的样本零水平面积为零。故正、负区域由对径映射一一对应、面积相等，且总面积 $4\pi$，所以 $A_0=1/2$ 几乎必然。对 $a\ne0$，$p_3=1$、$p_0=0$，(37.8) 给 $\operatorname{Var}(A_a)\ge\varphi(a)^2a^2/14>0$。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

由生成函数可得 $\mathrm H_j(-z)=(-1)^j\mathrm H_j(z)$，所以奇编号 $j$ 时 $\mathrm H_j(0)=0$。在 (37.6) 的系数 $\mathrm H_{k-1}(0)^2$，若 $k$ 偶，则 $k-1$ 奇，因此系数零。奇角阶模型的 $\rho$ 是奇函数，所以对所有保留的奇数 $k$，$\rho^k$ 仍奇，其积分 $b_k=0$。因而整个方差级数为零，与逐样本半面积一致。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

此时 $Z(n)=G$ 全球共享一个标准正态，故 $A_a={\bf1}_{G>a}$，Bernoulli 参数 $Q(a)$，其方差 $Q(a)(1-Q(a))$。在 (37.6) 中所有 $b_k=1$，由 (37.4) 的 Parseval 关系，级数恰为该方差；该推导允许这种退化相关情形。零阈值再用 (37.10)，积分为 $\int_{-1}^1\pi/2\,dt=\pi$，除以 $4\pi$ 为 $1/4$，也与 $Q(0)=1/2$ 一致。与上一章的等值曲线证明不同，本章面积方差的公式不需要梯度方差严格正。

</div>


## 第38章　同一张球面随机图在不同阈值上的面积变化，哪些部分是共同的

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

由 $\mathrm H_0=1,\mathrm H_1(z)=z,\mathrm H_2(z)=z^2-1$，在 $a=0,b=1$ 时前三项分别为 $\varphi(0)\varphi(1)b_1$、零、零（第二项因 $\mathrm H_1(0)=0$，第三项因 $\mathrm H_2(1)=0$）。换成 $a=b=0$ 后第三项为 $\varphi(0)^2b_3/3!$，因为 $\mathrm H_2(0)=-1$ 两次相乘为一；是否严格为正还由 $b_3$ 决定。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

记权重顺序为 $w_-,w_0,w_+$，令 $w_0=-2$。第二阶条件为 $-w_-\varphi(1)+w_+\varphi(1)=0$，故两边权重相等。第一阶条件为 $(w_-+w_+)\varphi(1)-2\varphi(0)=0$，得到 $w_-=w_+=\varphi(0)/\varphi(1)=e^{1/2}$。第三阶系数为
$$
 C_3=\frac1{3!}\sum_j w_j\varphi(a_j)(a_j^2-1)
     =\frac{2\varphi(0)}6=\frac{\varphi(0)}3.
$$
正负一处第三阶系数都为零，非零贡献完全来自零阈值。如果场的 $b_3=0$，这一阶面积积分也会消失，但那不是阈值权重导致的系数消失。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

纯奇角阶使 $Z(-n)=-Z(n)$。由对径映射保持面积，$\mu\{Z>a\}=\mu\{Z<-a\}$；对固定阈值 $-a$，等值集几乎必然面积零（可由 Fubini 和点值的连续分布得到），故 $A_{-a}=1-\mu\{Z<-a\}=1-A_a$ 几乎必然。因此
$\operatorname{Cov}(A_a,A_{-a})=\operatorname{Cov}(A_a,1-A_a)=-\operatorname{Var}(A_a)$。这既可由反对称性直接推出，也与 (38.4) 中奇阶积分消失一致。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

令 $p=Q(a)$，则中间带指示的成功概率 $1-2p$，故 $\operatorname{Var}(E_a)=(1-2p)2p$。$O_a$ 以概率 $p,p,1-2p$ 分别取 $1,-1,0$，均值零，方差 $2p$。由于 $E_a$ 在 $G>a$ 与 $G<-a$ 时取相同值、$O_a$ 在这两事件符号相反，而中间带 $O_a=0$，乘积期望恰为零。二者不独立：$|O_a|=0$ 恰当 $E_a=2p$，两个事件完全等价且概率 $1-2p$ 严格在零和一之间。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

无零角阶时 $Z$ 在球面上的平均为零，因为所有正角阶球谐与常数正交，所以 $B_1=0$，由 (38.7) 第一积分恒为零。第二积分为 $B_2/2$，由 $\operatorname{Var}(B_2)=2b_2$ 得
$$
 \operatorname{Var}\left(\int_{\mathbb R}aX_a\,da\right)
 =\frac{b_2}{2}=\frac12\sum_{\ell\ge1}\frac{p_\ell^2}{2\ell+1}.
$$
单一角阶时仅一个谱权重为一，结果为 $1/[2(2\ell+1)]$。

</div>

## 第39章　单一球谐角阶的幅度波动与超阈面积，怎样从同一个随机能量中分离

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

$\ell=2$ 给 $d=5$。实际样本能量为 $S/5$，其中 $S\sim\chi_5^2$，故均值一、方差 $10/25=2/5$，中心化得到 $B_2=S/5-1$ 仍有方差 $2/5$。第三十七章单角阶 $b_2=1/5$，因此 $2!b_2=2/5$ 与此一致。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

当 $d=5$，有 $\Gamma(5/2)=3\sqrt\pi/4$、$\Gamma(2)=1$，故 $f_5(v)=\tfrac34(1-v^2)$，$|v|<1$。令 $t=a/r\in(0,1)$，从 (39.4) 得
$$
 Q_5(t)=\frac34\int_t^1(1-v^2)dv
       =\frac12-\frac34t+\frac14t^3
       =\frac12-\frac{3a}{4r}+\frac{a^3}{4r^3}.
$$
当 $r\le a$ 时条件均值为零，本题开区间公式在 $t=1$ 也连续到零。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

由 (39.6) 对 $a>0$ 有 $A_a=0$ 恰当 $R\le a$（包括端点零概率），所以该点质量为 $\Pr(\chi_3^2\le a^2)$。当 $r>a$ 时，$y=(1-a/r)/2$ 严格单调，值域 $(0,1/2)$，反函数 $r=a/(1-2y)$、导数 $2a/(1-2y)^2$。由 $\chi_3$ 密度 $f_R(r)=\sqrt{2/\pi}\,r^2e^{-r^2/2}$，连续部分的无条件密度为
$$
 f_{A_a}(y)=\sqrt{\frac2\pi}
          \frac{2a^3}{(1-2y)^4}
          \exp\left[-\frac{a^2}{2(1-2y)^2}\right],
 \qquad0<y<1/2.
$$
其积分为 $\Pr(R>a)$，与上述零点质量相加为一；不应把这一连续部分单独重新归一化，除非明确条件于 $R>a$。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

记 $\mu_j=\mathbb ES^j$。由给定矩式，
$$
 \mathbb ET_2=\mu_2-2(d+2)\mu_1+d(d+2)=0,
$$
且 $\mathbb ET_1T_2=\mathbb E ST_2=\mu_3-2(d+2)\mu_2+d(d+2)\mu_1=0$。由前述正交关系，$\mathbb ET_2^2=\mathbb E[S^2T_2]$，故
$$
 \begin{aligned}
 \mathbb ET_2^2
 &=\mu_4-2(d+2)\mu_3+d(d+2)\mu_2\\
 &=d(d+2)[(d+4)(d+6)-2(d+2)(d+4)+d(d+2)]\\
 &=8d(d+2).
 \end{aligned}
$$
对于 $a=1,d=5$，下界两项合计为 $\varphi(1)^2[1/10+4/(8\cdot5\cdot7)]=\varphi(1)^2(4/35)$。其中四阶径向项为 $\varphi(1)^2/70$。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

归一后一阶场为 $\widetilde Z(n)=\sqrt3\,U\cdot n$（可作确定旋转坐标变换）。对任意 $U$，$U\cdot n$ 在均匀球面点上都均匀分布于 $[-1,1]$，故 $\widetilde A_a$ 恒为 $Q_3(a/\sqrt3)$，在 $a=1$ 时为 $(1-1/\sqrt3)/2$。单点分布不再是标准正态，而是 $[-\sqrt3,\sqrt3]$ 上均匀。从尾部可见差别：$a\ge\sqrt3$ 时它恒为零，可是有限 $a$ 的标准正态尾概率 $Q(a)>0$。

</div>


## 第四十章习题解答

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

对于 $S^{d-2}$ 上均匀向量，第一坐标密度是 $\Gamma((d-1)/2)[\sqrt\pi\,\Gamma((d-2)/2)]^{-1}(1-v^2)^{(d-4)/2}$。求绝对值均值时，
$$
 2\int_0^1 v(1-v^2)^{(d-4)/2}dv=\frac2{d-2}.
$$
使用 $\Gamma(d/2)=((d-2)/2)\Gamma((d-2)/2)$，得到 (40.3)。条件于 $U_1=v$，第二坐标是 $\sqrt{1-v^2}$ 乘该坐标，故
$$
 f_d(v)\mathbb E(|U_2|\mid U_1=v)
 =\frac{\Gamma(d/2)}{\sqrt\pi\,\Gamma((d-1)/2)}
   (1-v^2)^{(d-3)/2}\sqrt{1-v^2}
   \frac{\Gamma((d-1)/2)}{\sqrt\pi\,\Gamma(d/2)}
 =\frac{(1-v^2)^{(d-2)/2}}\pi .
$$

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

给定 $R=r$，一阶场沿系数方向的物理球面坐标为 $u/r$。若 $u=r/2$，纬圈的欧氏半径 $\sqrt{1-1/4}=\sqrt3/2$，长度 $\pi\sqrt3$；若 $u=0$，为大圆长度 $2\pi$。$\ell=1$ 给 $w=1,d=3$，(40.6) 的函数值正是这两个数。这里按给定半径计算指定阈值的函数值，并不是在随机 $R$ 上用固定阈值的正则性定理处理任意随机阈值。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

$\ell=2$ 时 $d=5,w=3$。按实际能量归一化的均值由 (40.7) 为
$$
 \mathbb E\widehat\Lambda_1
 =2\pi\sqrt3(1-1/5)^{3/2}=2\pi\sqrt3(4/5)^{3/2}.
$$
原标准 Gaussian 场的均值为 $2\pi\sqrt3 e^{-1/2}$。由于 $(4/5)^{3/2}\approx0.716>e^{-1/2}\approx0.607$，在此有限角阶和阈值上归一化后平均长度更大。该比较不宣称对任意阈值都同方向。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

使用 $\mathbb ES=d,\ \mathbb ES^2=d(d+2),\ \mathbb ES^3=d(d+2)(d+4),\ \mathbb ES^4=d(d+2)(d+4)(d+6)$，有
$$
 \mathbb E(S-d)^4
 =\mathbb ES^4-4d\mathbb ES^3+6d^2\mathbb ES^2-4d^3\mathbb ES+d^4
 =12d^2+48d.
$$
由 Markov 不等式，
$$
 \Pr(|S-d|>d/2)\le 16(12d^2+48d)/d^4
                     =192/d^2+768/d^3.
$$
对于很小的 $d$ 可再与一取最小；大 $d$ 时为 $O(d^{-2})$。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

零阈值等值集为 $\{n:RU\cdot e(n)=0\}$。几乎必然 $R>0$，所以它与 $\{n:U\cdot e(n)=0\}$ 完全相同，长度是 $U$ 的函数。因为 $U$ 与 $R$ 独立，零线长度与 $R$ 也独立，因而条件均值为常数是真。反之只有条件均值为常数一般不足以推出独立，因为不同条件分布可以具有相同均值和不同方差。在非零阈值下等值集条件为 $U\cdot e(n)=u/R$，同时依赖方向与半径；(40.6) 给的是条件均值，除特别情况外不能替代完整条件分布。

</div>

## 第四十一章习题解答

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

原密度为 $(2\pi)^{-d_j/2}e^{-|g|^2/2}$，尺度改为 $e^t$ 后的密度为
$(2\pi)^{-d_j/2}e^{-d_jt}e^{-e^{-2t}|g|^2/2}$。相除得到正文的 $\rho_t=e^{-d_jt}\exp[(1-e^{-2t})|g|^2/2]$。求对数导数为 $-d_j+e^{-2t}|g|^2$，且 $\rho_0=1$，故 $\rho'_0=|g|^2-d_j$。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

共同放缩时 $v(t)=e^{2t}v$、$w(t)=e^{2t}w$，因此 $w(t)/v(t)$ 不变，平均长度为
$L(t)=2\pi\sqrt{w/v}\exp[-e^{-2t}u^2/(2v)]$。对 $t=0$ 求导得 $L'(0)=L_u u^2/v$。另一方面这等于各个块方差尺度导数之和 $L_u\sum_j B_j(u)$，核对 (41.5)。若 $u=0$，均值不变；甚至样本零等值集也不变，故共同方向取消不只是一阶近似。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

$\ell=2$ 给 $d_2=5$、$w/v=3$，且 $v=1,u=1$。所以 $L_1=2\pi\sqrt3 e^{-1/2}$、$B_2(1)=1$。完整二次投影是 $L_1 W_2/(2d_2)=\pi\sqrt3 e^{-1/2} W_2/5$，方差下界为
$$
 \operatorname{Var}(\Lambda_1)\ge L_1^2/(2d_2)
    = \frac{6\pi^2}{5e}.
$$
这里 $W_2$ 表示角阶二的中心能量，而非第四阶能量多项式。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

$d_1=3,d_2=5$，故 $v_1/v=3/8,v_2/v=5/8$。$w_1/v_1=1,w_2/v_2=3$，所以 $w/v=(3+15)/8=9/4$，并且 $w_1/w=1/6,w_2/w=5/6$。因此
$$
 B_1(0)=1/6-3/8=-5/24,\qquad B_2(0)=5/6-5/8=5/24.
$$
$L_0=3\pi$，代 (41.4) 得方差下界
$$
 (3\pi)^2(25/576)(1/6+1/10)=5\pi^2/48.
$$
两个响应系数恰互相抵消，但各自平方为正。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

取标准实一阶球谐基的一次坐标形式，场可写为 $X(n)=A+B\cdot n$，其中 $A$ 是中心正态随机常数，$B$ 是独立的非退化三维各向同性 Gaussian 向量（在 $C_0=C_1=C$ 的归一化中，$A=\sqrt{C/(4\pi)}G_0$，$B=\sqrt{3C/(4\pi)}(G_1,G_2,G_3)$）。若 $|A|<|B|$，零等值线为纬圈，其半径是 $\sqrt{1-A^2/|B|^2}$，长度
$$
 \Lambda_0=2\pi\sqrt{1-A^2/|B|^2}.
$$
若 $|A|>|B|$ 没有零线，长度为零；等号的情况概率为零。独立非退化系数使 $|A|<|B|$ 与 $|A|>|B|$ 都有正概率，因此长度并非几乎必然的同一常数，与例题41.5的严格正方差下界一致。

</div>


## 第四十二章习题解答

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

由 $t^2=\frac13P_0(t)+\frac23P_2(t)$，利用 Legendre 正交性 $\frac12\int_{-1}^1P_jP_\ell=\delta_{j\ell}/(2\ell+1)$，得 $\lambda_0=1/3,\lambda_2=(2/3)/5=2/15$，其余乘子为零。亦可直接积分 $\frac12\int t^2=1/3$、$\frac12\int t^2(3t^2-1)/2=2/15$。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

由 (42.4) 和正交关系，$\lambda_\ell(P_j)=\delta_{j\ell}/(2j+1)$。因此 $T_{P_j}$ 仅保留 $\mathcal H_j$ 分量并乘 $1/(2j+1)$，即是到该空间的正交投影算子的 $1/(2j+1)$ 倍。也可直接从加法核 (42.2) 的比例关系看到。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

由 $\mathcal P_\ell(x,y)=\sum_m Z_{\ell m}(x)Z_{\ell m}(y)$ 与各 $Z_{\ell m}$ 的正交归一性，

$$
 \int \mathcal P_\ell(x,y)^2d\sigma(y)
 =\sum_mZ_{\ell m}(x)^2=\mathcal P_\ell(x,x)=2\ell+1.
$$

再把核替换为 $(2\ell+1)P_\ell(x\cdot y)$，并用内积变量在 $[-1,1]$ 上密度为 $1/2$，得 $(2\ell+1)^2\frac12\int_{-1}^1P_\ell(t)^2dt=2\ell+1$，即 $\frac12\int P_\ell^2=1/(2\ell+1)$。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

对 $t\in[-1,1]$，$k(t)\ge1-1/2=1/2>0$，所以若 $f\ge0$，积分 (42.3) 的被积函数非负，得到 $T_kf\ge0$。但 $k=P_0-\frac12 P_1$，由 (42.4) 给 $\lambda_0=1,\lambda_1=-1/6$，其余为零。第一个非零角阶乘子为负，所以由推论42.3，不是半正定算子。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

对任意给定 $t\in[-1,1]$ 选两个球面点 $x,y$ 使 $x\cdot y=t$。有限核矩阵的半正定性给

$$
 \begin{pmatrix}k(1)&k(t)\\k(t)&k(1)\end{pmatrix}\succeq0 .
$$

以 $(1,1)^{\mathsf T}$ 和 $(1,-1)^{\mathsf T}$ 作二次型测试，分别给 $2(k(1)+k(t))\ge0$、$2(k(1)-k(t))\ge0$。因此 $-k(1)\le k(t)\le k(1)$，即所求。

</div>

## 第四十三章习题解答

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

零角阶的乘子为一，第一角阶为 $e^{-2t}$，第二角阶为 $e^{-6t}$。于是 $H_t f=3+e^{-2t}Y_1+2e^{-6t}Y_2$。两个非零角阶互相正交，且各函数单位范数，所以

$$
 \|H_tf-3\|_2^2=e^{-4t}+4e^{-12t}.
$$

这也说明不同角阶的能量有不同的精确衰减时标。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

由对称性和 (43.3)，对固定 $y$，$\int k_t(x,y)d\sigma(x)=1$。因连续 $f$ 有界，可交换积分，

$$
 \int H_tf(x)d\sigma(x)=\int f(y)\left(\int k_t(x,y)d\sigma(x)\right)d\sigma(y)
 =\int f\,d\sigma.
$$

对每个 $x$，$k_t(x,y)d\sigma(y)$ 是概率测度，所以由 Cauchy–Schwarz
$|H_tf(x)|^2\le\int k_t(x,y)|f(y)|^2d\sigma(y)$。对 $x$ 积分再用另一变量质量一，即 $\|H_tf\|_2^2\le\|f\|_2^2$。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

$H_tf=0$ 的 Fourier–球谐分量满足 $e^{-t\ell(\ell+1)}f_\ell=0$，每个乘子严格正，所以全部 $f_\ell=0$，完备性给 $f=0$。然而任取每个角阶的单位球谐 $Z_\ell$，有 $\|Z_\ell\|_2=1$ 且 $\|H_tZ_\ell\|_2=e^{-t\ell(\ell+1)}\to0$。若存在有界逆（甚至只在其像上的有界逆），就应有 $1=\|Z_\ell\|_2\le C\|H_tZ_\ell\|_2$，矛盾。因此无有界逆，不能将纯数学热平滑的形式逆当作有界算子。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

三层部分迹为

$$
 \Theta_{\le2}(t)=1+3e^{-2t}+5e^{-6t},
$$

因为相应特征值重数为一、三、五。真实热迹后续每项 $(2\ell+1)e^{-t\ell(\ell+1)}$（$\ell\ge3$）均严格正，因此 $t>0$ 时真实迹严格大于部分迹。部分迹只说明这些低角阶的有限贡献，并不近似计入全部小时间高阶增长。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

由第43.4节，对角核恒为 $\Theta(t)$，且规范化测度质量一，所以 $\int k_t(x,x)d\sigma(x)=\Theta(t)$。乘 $t$ 并取极限由 (43.9) 得一。若使用面积测度写核，$\widetilde k_t(x,x)=\Theta(t)/(4\pi)$，所以固定点的 $t\widetilde k_t(x,x)$ 极限为 $1/(4\pi)$。而对全球面积积分乘 $t$ 仍趋一，因为规范化因子被面积测度总质量抵消。

</div>


## 第四十四章习题解答

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

因 $P_\ell(1)=1$，生成函数为 $F(r)=1/(1-r)$，故 $F(r)+2rF'(r)=(1+r)/(1-r)^2$。而对角线 $x=y$ 的 (44.4) 分母是 $(1-r)^3$，故 $K_r(x,x)=(1-r^2)/(1-r)^3=(1+r)/(1-r)^2$，完全一致。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

常数二属于零次球谐，$x_3$ 属于一次球谐（它是齐次调和多项式 $z_3$ 的边界值）。由 (44.6) 得 $U(rx)=2+rx_3$。因为 $z=rx$，故 $U(z)=2+z_3$，直接是球内调和函数且在边界等于 $f$。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

$f\in\mathcal H_3$ 时 $\mathcal P_r f=r^3f$，所以
$\mathcal P_{1/2}\mathcal P_{1/3}f=(1/2)^3(1/3)^3f=(1/6)^3f$，恰等于 $\mathcal P_{1/6}f$，与 (44.11) 的乘法半群关系一致。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

令 $\varepsilon=(1-r)^{1/4}$，则 $\omega_f(\varepsilon)\le L(1-r)^{1/4}$。在 $r\ge1/2$ 时利用 $1-r^2\le2(1-r)$ 和 $r^{-3/2}\le2^{3/2}$，(44.9) 第二项至多
$2\|f\|_\infty\cdot2^{5/2}(1-r)^{1/4}$。
于是

$$
 \|\mathcal P_r f-f\|_\infty
 \le (L+2^{7/2}\|f\|_\infty)(1-r)^{1/4}.
$$

这是由简单核尾界得到的显式保证，并非最佳可能速率。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

零均值给 $\Pi_0 f=0$，由正交展开
$\|\mathcal P_r f\|_2^2=\sum_{\ell\ge1}r^{2\ell}\|\Pi_\ell f\|_2^2\le r^2\sum_{\ell\ge1}\|\Pi_\ell f\|_2^2=r^2\|f\|_2^2$。若 $0<r<1$，则 $\ell>1$ 时 $r^{2\ell}<r^2$，故等号恰要求全部高于一次的分量为零，即 $f\in\mathcal H_1$（包括零函数）。

</div>

## 第四十五章习题解答

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

一次球谐的调和延拓为 $U(z)=z_3$，梯度是单位向量 $e_3$，其平方范数恒一。单位球体积 $4\pi/3$，所以归一能量为 $1/3$。法向导数 $\partial_\nu U(x)=e_3\cdot x=x_3$，即 $\Lambda f=f$。球面三个坐标的平方平均由对称性相同、和恒一，故 $\|x_3\|_2^2=1/3$，与 (45.3) 的一次谱能量一致。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

由 (45.5)，$\mathcal D(U)=2\cdot3+4\cdot2=14$。由 $\Lambda$ 的谱公式，平方范数 $\|\Lambda f\|_2^2=2^2\cdot3+4^2\cdot2=44$。半径 $R=1/2$ 内使用 (45.4)，得到

$$
 6(1/2)^5+8(1/2)^9
  =\frac3{16}+\frac1{64}
  =\frac{13}{64}.
$$

零次分量在三者中均无贡献。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

$\nabla U=e_3$，$\nabla W=-2z$，交叉梯度点积为 $-2z_3$，在关于原点对称球体上的积分为零。故能量差仅为

$$
 \mathcal D(W)=\frac1{4\pi}\int_{\mathbb B^3}4\|z\|^2\,dz
      =4\int_0^1r^4\,dr=\frac45.
$$

所以 $\mathcal D(V)-\mathcal D(U)=4/5>0$。边界上 $W=0$，二者确实满足同一边界值，核对 Dirichlet 最小能量原理。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

因 $e^{-\tau}=1/2$，(45.10) 给 $\Theta_P(\tau)=(1+1/2)/(1-1/2)^2=6$，核对角值也为六。直接由几何级数 $\sum_{\ell\ge0}2^{-\ell}=2$、$\sum_{\ell\ge0}\ell 2^{-\ell}=2$，原和为 $2+2\cdot2=6$，一致。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

$T_\tau f=e^{-\tau}f_1+e^{-2\tau}f_2$，故正交性给
$\|T_\tau f\|_2^2=e^{-2\tau}+e^{-4\tau}$。对这一边界值作调和延拓，其能量为 $e^{-2\tau}+2e^{-4\tau}$。范数平方时间导数为 $-2e^{-2\tau}-4e^{-4\tau}$，恰为负两倍该能量。这说明边界 Poisson 半群的 $L^2$ 耗散与球体内 Dirichlet 能量的对应。

</div>


## 第四十六章习题解答

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

对 $s\in[1/2,1]$，写 $v(1)=v(s)+\int_s^1v'(r)dr$。平方后用 $|a+b|^2\le2|a|^2+2|b|^2$ 及 Cauchy–Schwarz，得 $|v(1)|^2\le2|v(s)|^2+\int_{1/2}^1|v'(r)|^2dr$。将其在 $s$ 的区间取平均，给 $4\int_{1/2}^1|v|^2dr+\int_{1/2}^1|v'|^2dr$。在该区间 $r^2\ge1/4$，所以不超过 $16\int_0^1r^2|v|^2dr+4\int_0^1r^2|v'|^2dr$，即径向特殊情形。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

延拓为 $U(rx)=r^\ell f(x)$。体积平方范数为 $\int_0^1r^{2\ell+2}dr\,\|f\|^2=1/(2\ell+3)$；第四十五章的 Green 能量公式给梯度能量为 $\ell\|f\|^2=\ell$，故总 $H^1$ 范数平方为 $\ell+1/(2\ell+3)$。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

常数边界只有零次分量；其调和延拓就是体积常数一，梯度为零，所以能量零且非负性保证最小。由定理46.3 的唯一性，其他合法有限能量竞争者若也取零能量，必须几乎处处等于该常数。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

(46.5) 给迹的加权谱和至多 $16\cdot2^2=64$。若 $\ell>L$，则 $(1+\ell)\ge L+2$，所以
$\sum_{\ell>L}\|\Pi_\ell\operatorname{Tr}v_n\|_2^2\le64/(L+2)$。该界随截断次数增大统一趋零，而有限次数分量落在有限维有界集合，存在收敛子列。逐级提取及尾部控制得到在整个 $L^2$ 中收敛的子列。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

将 $U$ 取有限谐波调和延拓的序列逼近，按 (46.7) 在体积 $H^1$ 内收敛；对 $w$ 取闭球邻域光滑函数 $w_n$ 在 $H^1$ 内逼近。对固定有限谐波延拓，Green 恒等式把梯度内积变为其法向导数与 $w_n$ 的边界限制的内积。迹算子连续且 $\operatorname{Tr}w=0$，故令 $n\to\infty$ 后该值为零。再令有限谐波截断次数增大，延拓梯度在 $L^2$ 内收敛，给 $\nabla U$ 与 $\nabla w$ 的内积零。

</div>

## 第四十七章习题解答

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

由 (47.3)，$f_a=(2/(2+3))g=(2/5)g$。最小能量为 $a\ell/(a+\ell)=6/5$；梯度能量由调和延拓公式为 $\ell\|f_a\|^2=3\cdot4/25=12/25$。边界罚为 $2\|(2/5-1)g\|^2=18/25$，两项合为 $30/25=6/5$。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

$g$ 仅有零次分量，(47.3) 的零次乘子为一，故 $f_a=g=c$，调和延拓恒为 $c$。梯度为零、迹与 $g$ 恰等，故 $\mathcal E_a(c)=0$；两项皆非负，且定理47.1 已证唯一最小解，所以结论成立。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

零次分量被 $R_a$ 保持，而任意 $\ell\ge1$，乘子 $a/(a+\ell)\le a/(a+1)$。正交求和得
$$
 \|R_ag-\Pi_0g\|_2^2
   =\sum_{\ell\ge1}\left(\frac a{a+\ell}\right)^2\|g_\ell\|_2^2
   \le\left(\frac a{a+1}\right)^2\|g-\Pi_0g\|_2^2.
$$
开方即得。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

若 $g\in H^1$，则 $\sum_\ell\ell^2\|g_\ell\|_2^2$ 有限，取 $s=1$ 给误差不超过 $a^{-1}(\sum_\ell\ell^2\|g_\ell\|^2)^{1/2}$；若 $g\in H^{1/2}$，则取 $s=1/2$ 给 $a^{-1/2}(\sum_\ell\ell\|g_\ell\|^2)^{1/2}$。这两个谱和分别是对应的 $\Lambda$ 与 $\Lambda^{1/2}$ 作用后平方范数。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

对每个有限 $a>0$，式 (47.3) 中的乘子衰减如 $1/\ell$，故 $g\in L^2$ 即保证解的迹属于 $H^1$，调和延拓具有有限能量；(47.4) 的最小能量也不超过 $a\|g\|_2^2$。然而随 $a\to\infty$，该最小能量单调增至 $\sum_\ell\ell\|g_\ell\|^2=\infty$。由上一章迹定理，该 $g$ 不是任何 $H^1$ 函数的合法精确迹，因而不可能用统一有限能量实现精确边界限制。

</div>
