# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 在命题 1.4 和命题 1.5 中代入 $L=\pi$：

| 模型 | 按重数排列的前四项 | 最小正特征值的特征空间的一组基 |
| --- | --- | --- |
| Dirichlet 区间 | $1,4,9,16$ | $\sin x$ |
| Neumann 区间 | $0,1,4,9$ | $\cos x$ |
| 圆 | $0,4,4,16$ | $\cos(2x)$、$\sin(2x)$ |

前两个模型的正值都是 $n^2$，而圆的正值是 $4n^2$，每个出现两次。由式（1.2），三个最小正值对应的角频率依次是 $c,c,2c$，比为 $1:1:2$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 因为 $w$ 与 $x$ 无关，$w_{xx}=0$，所以式（1.1）化为 $T''=0$。用给定的初位移和初速度确定两个积分常数，得到
$$
w(x,t)=p+qt.
$$
固定端要求每一时刻的端点位移都为零，即 $p+qt$ 对所有 $t$ 都为零，故只有 $(p,q)=(0,0)$ 可行，解为 $w=0$。自由端要求端点斜率为零，而 $w_x$ 处处为零，所以任意 $(p,q)$ 都可行。

自由端的空间因子可以取 $u(x)=1$，由命题 1.2，它对应 $\lambda=0$。若 $q\ne0$，位移随时间匀速变化；对任何 $P>0$，都有 $T(t+P)-T(t)=qP\ne0$。它虽不静止，却也不是周期振动。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 式（1.3）的分部积分恒等式不依赖于具体的端点条件。这里 $u(0)=0$、$u'(L)=0$，因此端点项仍为零。若 $u$ 不恒为零，$\int_0^L u^2\,dx>0$，故 $\lambda\ge0$。若 $\lambda=0$，则 $\int_0^L (u')^2\,dx=0$，由 $u'$ 的连续性知 $u$ 是常数，再由 $u(0)=0$ 得 $u=0$。所以零值也不是特征值。

设 $\lambda=k^2>0$。由引理 1.3，$u=A\cos(kx)+B\sin(kx)$；由 $u(0)=0$ 得 $A=0$。非零解要求 $B\ne0$，因而
$$
u'(L)=kB\cos(kL)=0
\quad\Longleftrightarrow\quad
kL=\left(n+\tfrac12\right)\pi,\qquad n=0,1,2,\ldots.
$$
反过来，对每个这样的 $k$，所有 $B\sin(kx)$ 都满足方程和两端条件。因此全部特征值为
$$
\lambda=\left(\frac{(2n+1)\pi}{2L}\right)^2,\qquad n=0,1,2,\ldots.
$$
每个值的重数为 $1$，特征空间由 $\sin((2n+1)\pi x/(2L))$ 张成。命题 1.4 给出长为 $2L$ 的 Dirichlet 区间的正值 $(j\pi/(2L))^2$，$j=1,2,\ldots$。本题所得恰为其中 $j$ 是奇数的那些项。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 由命题 1.4 和命题 1.5，去掉零值和重数后，每张列表都形如 $h^2,4h^2,9h^2,\ldots$，其中 $h>0$。对长度为 $L$ 的任一区间，$h=\pi/L$；对周长为 $L$ 的圆，$h=2\pi/L$。两张列表相同必有相同的首项 $h^2$，所以 $h$ 相同；反过来，$h$ 相同就使每一项都相同。因此全部可能是：

- 两个都是区间：长度相等，两种端点条件可以相同，也可以不同。
- 两个都是圆：周长相等。
- 一个是区间、一个是圆：圆的周长是区间长度的两倍。

若保留正值的重数，区间的首个正值重数为 $1$，圆的首个正值重数为 $2$，第三种可能被排除。前两种仍成立，因为两个区间的正值都只出现一次，两个圆的正值都各出现两次。删去零值后，同长度的 Dirichlet 区间与 Neumann 区间仍无法区分。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 两种延拓在 $[0,L]$ 上都保留原函数 $u$。在 $[-L,0)$ 上，偶延拓取 $u(-x)$，奇延拓取 $-u(-x)$。在两段内部，直接求二阶导数可知反射和变号都保持方程 $-u''=\lambda u$。还需检查在 $0$ 处以及在 $-L,L$ 相接处能否粘好。

对偶延拓，$0$ 两侧的函数值都是 $u(0)$，$-L,L$ 的函数值都是 $u(L)$。在这两个接点，斜率分别是 $-u'(0)$ 与 $u'(0)$、$-u'(L)$ 与 $u'(L)$。Neumann 条件使它们都为零。对奇延拓，$0$ 两侧的函数值是 $-u(0)$ 与 $u(0)$，$-L,L$ 的函数值是 $-u(L)$ 与 $u(L)$。Dirichlet 条件使它们都为零。奇延拓在负半段的导数是 $u'(-x)$，所以在这两个接点，斜率分别都等于 $u'(0)$ 和 $u'(L)$。两种延拓的值和斜率均已接好；与定义 1.1 后的粘接论证一样，二阶导数是函数值乘以 $-\lambda$，也能接好。因此得到圆上的 $C^2$ 解。

反过来，若圆上的解 $v$ 为偶函数，则 $v'$ 为奇函数，所以 $v'(0)=0$；又因周期性，$v'(-L)=v'(L)$，结合奇性可得 $v'(L)=0$。若 $v$ 为奇函数，则 $v(0)=0$，而 $v(-L)=v(L)$ 与 $v(-L)=-v(L)$ 一起给出 $v(L)=0$。所以限制到 $[0,L]$ 分别满足 Neumann 和 Dirichlet 条件。奇偶性从右半段唯一确定左半段，因此限制与相应延拓互为逆映射，而且都是线性的。

最后，任一圆上的解 $v$ 都有分解
$$
v(x)=\frac{v(x)+v(-x)}{2}+\frac{v(x)-v(-x)}{2}.
$$
两项仍满足同一个方程和周期条件，分别是偶解和奇解。既奇又偶的函数只能是零函数，所以分解唯一，两个子空间的维数相加。用前面证明的两个线性对应，就得到所求的重数之和。特别地，$\lambda=0$ 时，命题 1.2 给出的区间维数是 $1$ 与 $0$，相加所得的圆上零值空间只有偶的常数函数。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1。** 由命题 2.2 中对 $S_a(t)$ 的收敛性证明，可以把差写成从 $n=m+1$ 开始的尾和。令 $n=m+1+j$，其中 $j=0,1,\ldots$。由于 $j^2\ge j$，
$$
(m+1+j)^2=(m+1)^2+2(m+1)j+j^2
\ge (m+1)^2+(2m+3)j.
$$
尾和至少含有一个正项，并且由几何级数控制：
$$
0<\sum_{n=m+1}^{\infty}e^{-atn^2}
\le e^{-at(m+1)^2}\sum_{j=0}^{\infty}e^{-at(2m+3)j}
=\frac{e^{-at(m+1)^2}}{1-e^{-at(2m+3)}}.
$$
对 $Z_C(2\pi,1)$，由命题 2.2 取 $a=1$、$t=1$、$m=2$，并把正谱的尾和乘以二。所得近似值偏小，误差满足
$$
0<Z_C(2\pi,1)-(1+2e^{-1}+2e^{-4})\le \frac{2e^{-9}}{1-e^{-7}}.
$$

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2。** 把 $L$ 改成 $rL$，命题 2.2 中圆与区间的正本征值都乘以 $r^{-2}$，重数和零本征值不变。于是指数中的 $t\lambda$ 变成 $(t/r^2)\lambda$。按定义 2.1 逐项比较两个收敛的谱和，即得 $Z_X(rL,t)=Z_X(L,t/r^2)$。

将 $Z_X(L,t_j)=Z_Y(M,t_j)$ 乘以 $\sqrt{4\pi t_j}$，沿给定序列取极限。命题 2.4 给出左侧极限为 $L$，右侧为 $M$，所以 $L=M$。这时若 $X\ne Y$，例题 2.5 说明同长度的两个热迹在每个正时间都严格不等，与任意一个 $t_j$ 处的等式矛盾。因此 $X=Y$。这一判断用到了正时间的严格比较；主项相同只够推出长度相同。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3。** 按第 2.1 节重述的第一章谱公式，三种情形的 $(m_0,\lambda_+,m_+)$ 分别为
$$
\begin{array}{c|ccc}
X & m_0 & \lambda_+ & m_+\\ \hline
C & 1 & (2\pi/L)^2 & 2\\
D & 0 & (\pi/L)^2 & 1\\
N & 1 & (\pi/L)^2 & 1
\end{array}
$$
令 $a=\lambda_+>0$。命题 2.2 给出 $Z_X(L,t)-m_0=m_+S_a(t)$。用练习 2.1 在 $m=1$ 时的估计，
$$
0<e^{at}S_a(t)-1
\le \frac{e^{-3at}}{1-e^{-5at}}.
$$
当 $t\to\infty$ 时，右侧趋于零，故 $e^{at}S_a(t)\to 1$，从而得到第二个极限。又因为 $e^{at}S_a(t)$ 有有限极限，而 $e^{-at}\to 0$，所以 $S_a(t)\to 0$。代回热迹公式即得第一个极限。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4。** 若 $u$ 是非零本征函数，用 $\overline{u}$ 乘本征方程后积分。分部积分的边界项在左端由 $u(0)=0$ 消去，在右端由 $u'(L)=0$ 消去，故
$$
\lambda\int_0^L |u(x)|^2\,dx=\int_0^L |u'(x)|^2\,dx.
$$
所以 $\lambda$ 为非负实数。若 $\lambda=0$，则连续函数 $u'$ 恒为零，$u$ 是常函数，再由 $u(0)=0$ 得 $u=0$，与本征函数非零矛盾。

若 $\lambda>0$，方程 $-u''=\lambda u$ 的一般解是余弦和正弦的线性组合。$u(0)=0$ 消去余弦项，故 $u(x)=B\sin(\sqrt{\lambda}\,x)$，其中 $B\ne 0$。第二个端点条件等价于 $\cos(\sqrt{\lambda}\,L)=0$。因此全部本征值为
$$
\lambda_n=\left(\frac{(2n+1)\pi}{2L}\right)^2,\qquad n=0,1,2,\ldots .
$$
每个值都由对应的正弦实现，本征函数只余一个自由系数，故各为单重。

对 $t>0$，这些热权重恰是 $Z_D(2L,t)$ 中奇数下标的项。后者由命题 2.2 收敛，故奇数项子级数也收敛；偶数下标的项之和恰是 $Z_D(L,t)$。于是
$$
Z_{DN}(L,t)=Z_D(2L,t)-Z_D(L,t).
$$
按命题 2.4，两个 Dirichlet 热迹分别与 $2L/\sqrt{4\pi t}$ 和 $L/\sqrt{4\pi t}$ 相差一个落在 $[-1,0]$ 内的误差。两误差之差落在 $[-1,1]$ 内，所以
$$
\left|Z_{DN}(L,t)-\frac{L}{\sqrt{4\pi t}}\right|\le 1.
$$
这给出所求主项及误差界。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5。** 核函数 $K$ 在两端为零，且 $K'(b)=h/2$、$K'(b+h)=-h/2$、$K''=-1$。因此两次分部积分给出
$$
\int_b^{b+h}Kf''=-[K'f]_b^{b+h}+\int_b^{b+h}K''f
=\frac h2\bigl(f(b)+f(b+h)\bigr)-\int_b^{b+h}f.
$$
由于 $K$ 是开口向下的二次函数，在中点取得最大值 $h^2/8$。上式右侧积分形式的绝对值因而不超过 $\frac{h^2}{8}\int_b^{b+h}|f''(x)|\,dx$。

记 $I=\sqrt{\pi}/2$ 为第 2.2 节算得的高斯积分。这里 $M=\int_0^\infty |f''(x)|\,dx$ 有限：由 $f''(x)=(4x^2-2)e^{-x^2}$，只需再控制 $\int_0^\infty x^2e^{-x^2}\,dx$。对任意 $R>0$，分部积分给出
$$
\int_0^R x^2e^{-x^2}\,dx
=-\frac{R}{2}e^{-R^2}+\frac12\int_0^R e^{-x^2}\,dx
\le \frac I2.
$$
该积分随 $R$ 不减且有界，故有有限极限，从而 $M\le 4I$。

对 $b=0,h,\ldots,(N-1)h$ 的等式求和。内部端点各出现两次，最左和最右的端点各出现一次，所以
$$
\left|
h\left(\frac{f(0)}2+\sum_{n=1}^{N-1}f(nh)+\frac{f(Nh)}2\right)
-\int_0^{Nh}f(x)\,dx
\right|
\le \frac{h^2}{8}\int_0^{Nh}|f''(x)|\,dx.
$$
固定 $h>0$，令 $N\to\infty$。由引理 2.3，采样级数收敛，又有 $f(Nh)\to 0$。除以 $h$ 并代入 $f(0)=1$ 得
$$
\left|\sum_{n=1}^{\infty}f(nh)-\left(\frac{I}{h}-\frac12\right)\right|
\le \frac{Mh}{8}.
$$

按命题 2.2 的谱和公式，对 Dirichlet 区间取 $h=\pi\sqrt t/L$，得 $c_D=-1/2$。Neumann 区间再加上一个零模态，得 $c_N=1/2$。对圆取 $h=2\pi\sqrt t/L$，将正谱和乘以二，再加上一个零模态，常数项为 $2(-1/2)+1=0$，即 $c_C=0$。三个主项都是 $L/\sqrt{4\pi t}$；在 $L>0$ 固定时，各误差界均为常数乘以 $\sqrt t$。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。** 由命题 3.2 和定义 3.3，须找满足 $m^2/4+n^2\le5$ 的正整数有序对。若 $n\ge3$，左端已经超过 $5$。当 $n=1$ 时，$1\le m\le4$；当 $n=2$ 时，$1\le m\le2$。代回式（3.2），从小到大得到
$$
\frac{5\pi^2}{4},\quad 2\pi^2,\quad \frac{13\pi^2}{4},
\quad \frac{17\pi^2}{4},\quad 5\pi^2,\quad 5\pi^2.
$$
严格低于截止值的有 $4$ 个，不超过截止值的有 $6$ 个。等号来自 $(4,1)$ 和 $(2,2)$，所以相应本征空间的标准正交基为
$$
\sqrt2\sin(2\pi x)\sin(\pi y),\qquad
\sqrt2\sin(\pi x)\sin(2\pi y).
$$

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** 式（3.2）的两项分别随各自编号增大，所以最低本征值是 $\lambda_{11}=\pi^2(a^{-2}+b^{-2})$。因为 $ab=A$，
$$
\lambda_{11}
=\frac{2\pi^2}{A}+\pi^2(a^{-1}-b^{-1})^2.
$$
平方项为零当且仅当 $a=b$，此时两边都是 $\sqrt A$。若原正方形的边长是 $L>0$，改动后的两边为 $2L$ 和 $L/2$。改动前的最低本征值为 $2\pi^2/L^2$，改动后为 $(1/4+4)\pi^2/L^2$，所以变为原来的 $17/8$ 倍。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** 由命题 3.2，重数大于一等价于存在不同的正整数有序对 $(m,n)$、$(m',n')$ 给出相等的本征值。由式（3.2），相等的条件是
$$
m^2-m'^2=\frac{a^2}{b^2}(n'^2-n^2).
$$
若 $n'=n$，正整数条件迫使 $m'=m$，与两对编号不同矛盾。因此可以除以 $n'^2-n^2$，得到 $(a/b)^2$ 是有理数。

反过来，若 $(a/b)^2=p/q$，其中 $p,q$ 是正整数，取
$$
(m,n)=(2p+1,\,2q-1),\qquad
(m',n')=(2p-1,\,2q+1).
$$
四个编号都为正，两对编号也不同。计算得 $m^2-m'^2=8p$、$n'^2-n^2=8q$，恰好满足相等条件。于是这两个标准正交的振型落在同一本征空间内，重数至少为二。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 令 $U=a^{-2}$、$V=b^{-2}$。由命题 3.2，$\mu=\lambda_{11}=\pi^2(U+V)$。其他有序对满足
$$
\lambda_{mn}-\mu=\pi^2\bigl((m^2-1)U+(n^2-1)V\bigr).
$$
其中至少一个编号不小于 $2$，所以增量至少为 $3\pi^2\min(U,V)$。把较小系数对应的编号取成 $2$、另一个取成 $1$，就能达到这个下界。因此
$$
\min(U,V)=\frac{\nu-\mu}{3\pi^2},\qquad
\max(U,V)=\frac{\mu}{\pi^2}-\frac{\nu-\mu}{3\pi^2}.
$$
分别取这两个正数的平方根的倒数，就恢复了两条边长。

若两个编号都大于 $1$，或有一个编号大于 $2$，增量都严格超过上述下界。因此只有 $(2,1)$ 和 $(1,2)$ 可能给出 $\nu$。当 $U\ne V$ 时只有其中一对取到下界；当 $U=V$ 时两对都取到。故 $\nu$ 的重数为二当且仅当矩形是正方形。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。** 由命题 3.2，每个 $\lambda_{mn}>0$，所以
$$
e^{-t\lambda_{mn}}=t\int_{\lambda_{mn}}^\infty e^{-ts}\,ds.
$$
对所有有序对相加。被积函数非负，单调收敛定理允许先求和再积分。由定义 3.3，对每个 $s$，进入积分的项数正是 $N_R(s)$，故
$$
Z_R(t)=t\int_0^\infty e^{-ts}N_R(s)\,ds.
$$
命题 3.6 保证左端有限。这个公式用的是所有截止值的计数，不是某一个截止值以下的数据。

对核的误差，式（3.4）中被省去的项都满足 $\lambda_{mn}>\Lambda$，从而
$$
e^{-t\lambda_{mn}}
=e^{-t\lambda_{mn}/2}e^{-t\lambda_{mn}/2}
\le e^{-t\Lambda/2}e^{-t\lambda_{mn}/2}.
$$
同时，$|\phi_{mn}(z)\phi_{mn}(z')|\le4/(ab)$。对省去的项取绝对值后相加，再把剩下的指数和扩大为对所有有序对求和，得到
$$
\bigl|K_R(t;z,z')-K_R^{(\Lambda)}(t;z,z')\bigr|
\le \frac{4}{ab}e^{-t\Lambda/2}
\sum_{m,n\ge1}e^{-(t/2)\lambda_{mn}}
=\frac{4}{ab}e^{-t\Lambda/2}Z_R(t/2).
$$
右端不依赖 $z,z'$，因此也是所求上确界的上界。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1。** 这里 $|b|=\sqrt{2}>|a|=1$。按命题 4.2，解出 $x$ 得
$$
x=h(y)=\arccos\!\left(\frac{\cos y}{\sqrt{2}}\right),\qquad 0<y<\pi.
$$
代入 $y=0$ 与 $y=\pi$，得下端点 $(\pi/4,0)$ 和上端点 $(3\pi/4,\pi)$。由命题 4.4，左侧 $x<h(y)$ 与 $b$ 同号，故为负；右侧 $x>h(y)$ 为正。因为 $h(\pi/2)=\pi/2$，所以 $(\pi/4,\pi/2)$ 属于负域，$(3\pi/4,\pi/2)$ 属于正域。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2。** 两个指定点分别在左、右边的内部。按命题 4.2，只有 $|a|>|b|$ 的情形符合这一条件。这时 $a\ne0$，且端点纵坐标满足
$$
\cos p=-\frac ba,\qquad \cos q=\frac ba.
$$
于是 $\cos q=-\cos p=\cos(\pi-p)$。由于 $q$ 与 $\pi-p$ 都在 $(0,\pi)$ 内，余弦的单射性给出 $q=\pi-p$。

反过来，若 $p+q=\pi$，任选 $a\ne0$，令 $b=-a\cos p$。由于 $0<p<\pi$，有 $|\cos p|<1$，所以 $|a|>|b|$。命题 4.2 的左、右端点公式恰好给出所求两点。因此充要条件是 $p+q=\pi$，可行时系数比例由 $b/a=-\cos p$ 唯一确定。若 $p=\pi/2$，则 $q=\pi/2$、$b=0$，零线是 $y=\pi/2$。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3。** 在 $D$ 内可约去式（4.1）的正因子。因此若一点同时在两条零线上，就有
$$
b\cos x+a\cos y=0,\qquad d\cos x+c\cos y=0.
$$
两组系数不成比例，故 $bc-ad\ne0$。把 $\cos x,\cos y$ 视作未知量，这个齐次方程组只有零解。于是 $\cos x=\cos y=0$，在 $D$ 内只能是 $O$。反过来，$O$ 显然满足这两个方程。

由命题 4.2，第一条零线在 $O$ 附近是光滑图像，可以用 $x$ 或 $y$ 作参数，所得参数化具有非零速度。沿曲线对 $b\cos x+a\cos y=0$ 求导，并利用 $O$ 处 $\sin x=\sin y=1$，可知切向量 $(\xi,\eta)$ 满足 $b\xi+a\eta=0$。这个方程的解空间是一条直线，非零向量 $(a,-b)$ 就在其中，所以它是所求切向量。第二条零线相应的切向量是 $(c,-d)$。若两条切线相同，这两个向量便成比例，进而 $(a,b)$ 与 $(c,d)$ 成比例，与题设矛盾。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4。** 设 $R(x,y)=(\pi-x,\pi-y)$。反射后的两个正弦因子不变，两个余弦都变号，故由式（4.1）
$$
u_{a,b}(R(x,y))=-u_{a,b}(x,y).
$$
$R$ 是绕 $O$ 的半周旋转，保持面积，并且把正值区域双射到负值区域。命题 4.4 说明这正是两个符号域，所以它们面积相等。

由命题 4.2，零线是一个连续图像，其闭包可用 $[0,\pi]$ 上的连续函数表示；必要时交换横纵坐标。任取 $\varepsilon>0$，由闭区间上的一致连续性，可以把 $[0,\pi]$ 分成有限个小区间，使函数在每个小区间上的最大值与最小值之差小于 $\varepsilon$。对应的图像段可用一个以该小区间为底、以 $\varepsilon$ 为高的矩形盖住。所有矩形的总面积是 $\pi\varepsilon$。因为 $\varepsilon$ 可任意小，零线的面积为零。两个符号域面积相加就是 $\pi^2$，所以各为 $\pi^2/2$。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5。** 例题 4.5 根据第 3.1 节核对过，在这个四边固定、边长为 $\pi$ 的方形上，两项分别是特征值 $10$ 的振型。由线性，改用加号仍满足 $-\Delta v=10v$ 和零边界条件。用同一个三倍角恒等式，有
$$
v(x,y)=4\sin x\sin y\left(\cos^2 x+\cos^2 y-\frac12\right).
$$
这个函数在 $O$ 处为负，因而不是零函数。

映射 $(x,y)\mapsto(X,Y)=(\cos x,\cos y)$ 把 $D$ 连续地一一映到开方形 $(-1,1)^2$，逆映射为 $(X,Y)\mapsto(\arccos X,\arccos Y)$，也连续。令 $r=1/\sqrt{2}$。由于内部正弦因子为正，零集在新坐标中是圆 $X^2+Y^2=r^2$。这个圆整个在开方形内，逆映射保持曲线的闭合与无自交，故原零集是一条简单闭曲线。圆上 $|X|,|Y|\le r$，所以原曲线上 $x,y\in[\pi/4,3\pi/4]$，连同其闭包也不接触鼓面边框。

负值区域对应于圆内的开圆盘，任意两点可以用留在圆盘内的线段连接。正值区域对应于开方形中满足 $X^2+Y^2>r^2$ 的部分。取 $\rho=3/4$，于是 $r<\rho<1$。对这个区域内的任一点 $P=(X,Y)$，令 $Q=\rho P/\|P\|$。$P$、$Q$ 都在开方形内，连接它们的线段也在其中；它们又处在从原点出发的同一条射线上，线段上各点到原点的距离介于 $\|P\|$ 与 $\rho$ 之间，始终大于 $r$。这样可以先把任意两点各自沿线段接到半径为 $\rho$ 的圆上，再沿该圆的圆弧把它们连起来。故正值区域也是路径连通的。

经连续逆映射，这些路径给出原鼓面上的路径。由定义 4.1，正负区域不能属于同一符号域，因此 $v$ 恰有两个符号域。例题 4.5 的减号叠加有四个：特征值同为 $10$，所选叠加不同，符号域的数目也可以不同。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。**

1. 两列中存在相等的值，当且仅当存在正整数 $k,\ell$ 使 $k/a=\ell/b$，也就是 $k/\ell=a/b$。这要求 $a/b$ 为有理数。反过来，若 $a=pd,\ b=qd$，则 $k/\ell=p/q$ 的全部正整数解是 $k=pj,\ \ell=qj$，其中 $j\in\mathbb N_+$。所以
   $$
   U_a\cap U_b=\left\{(\pi j/d)^2:j\in\mathbb N_+\right\}.
   $$

2. 由命题 5.2，两个 Neumann 指标对 $(m,n)$ 和 $(m',n')$ 给出同一特征值，恰好在
   $$
   m^2-(m')^2=(a/b)^2\bigl((n')^2-n^2\bigr)
   $$
   时成立。若 $(a/b)^2$ 无理，右边括号内的整数必须是零，否则等式就会把 $(a/b)^2$ 表成两个整数的比。因此 $n=n'$；再由等式得到 $m=m'$，这里用到了指标非负。

   反过来，若 $(a/b)^2=p/q$，其中 $p,q$ 为正整数，取
   $$
   (m,n)=(2p+1,2q-1),\qquad
   (m',n')=(2p-1,2q+1).
   $$
   等式左边为 $8p$，右边为 $(p/q)\,8q=8p$。两组指标不同且都为正，故给出一个非单的 Neumann 特征值。

   对 $a=\sqrt3,\ b=1$，目标值对应 $m^2+3n^2=4$。非负整数解只有 $(2,0)$ 和 $(1,1)$：$n\ge2$ 时左边已经大于 $4$，而 $n=0,1$ 分别给出上述两解。Dirichlet 只计 $(1,1)$，重数为 $1$；Neumann 两个都计，重数为 $2$。轴上的贡献来自 $U_a$，不来自 $U_b$。此时 $a/b$ 无理，两条轴谱不相交，但一条轴谱仍与内部指标重合。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** 记长边为 $L=\max\{a,b\}$，短边为 $\ell=\min\{a,b\}$。由式 (5.2)，当 $0\le\Lambda<(\pi/L)^2$ 时，两个取整项都为零，故 $F(\Lambda)=1$。到 $\Lambda_*=(\pi/L)^2$ 时，长边对应的取整项第一次变成 $1$。短边对应的取整项在此处取 $\lfloor\ell/L\rfloor$，仅在 $\ell=L$ 时也变成 $1$。

因此第一次正阈值跳跃在 $\Lambda_*$，大小在非正方形时为 $1$、在正方形时为 $2$。由跳跃位置先得 $L=\pi/\sqrt{\Lambda_*}$。再由命题 5.4 的有界偏差，若记
$$
T=\lim_{\Lambda\to\infty}\frac{F(\Lambda)}{\sqrt{\Lambda}},
$$
则 $T=(L+\ell)/\pi$，所以 $\ell=\pi T-L$。两条边都由所给数据确定，不必另外知道面积。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** 在 $x$ 方向取正弦以满足端点值为零，在 $y$ 方向取余弦以满足端点导数为零。乘积
$$
w_{mn}(x,y)=\sin(m\pi x/a)\cos(n\pi y/b),
\qquad m\in\mathbb N_+,\quad n\in\mathbb N_0,
$$
满足四边上的指定条件，直接求导得到特征值 $q(m,n)$。

正弦系在 $L^2(0,a)$ 中完备，可将函数奇延拓到周期 $2a$ 的区间后使用命题 5.2 证明中的傅里叶完备性；余弦系的完备性由偶延拓得到。若一个函数与全部 $w_{mn}$ 正交，先沿 $x$ 对每个正弦积分，所得一元函数与全部 $y$ 方向余弦正交，因而为零。再用正弦系完备性，原函数也为零。所以这些乘积是完备正交系。对任意同一边值问题的特征函数 $u$，把 $-\Delta$ 从 $u$ 移到 $w_{mn}$ 时，竖直边上两者的值都为零，水平边上两者的法向导数都为零。因此边界项消失，得到 $(\lambda-q(m,n))\int_R u w_{mn}=0$。由完备性，重数就是满足 $q(m,n)=\lambda$ 的上述指标对数。因为 $m\ge1$，不存在零模态。

分开求和给出 $H_{\mathrm M}(t)=S_a(t)(1+S_b(t))$。用式 (5.3)，固定 $a,b$，令 $c=\min\{a^2,b^2\}$，得到
$$
H_{\mathrm M}(t)=\frac{ab}{4\pi t}
+\frac{a-b}{4\sqrt{\pi t}}-\frac14
+O(t^{-1}e^{-c/t}).
$$
常数 $-1/4$ 来自 $(-1/2)(1/2)$。周长阶的分子也可写成 $(2a-2b)/8$：Neumann 两边的总长度 $2a$ 带正号，Dirichlet 两边的总长度 $2b$ 带负号。恰在 $a=b$ 时两者抵消，虽然四条边都还在。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。**

1. 对每个 $\lambda\ge0$，
   $$
   e^{-t\lambda}=t\int_\lambda^\infty e^{-t\Lambda}\,d\Lambda.
   $$
   按重数求和。各项非负，可以对有限部分和积分后用单调收敛交换求和与积分。在给定的 $\Lambda$ 处，参与求和的正是满足 $\lambda\le\Lambda$ 的项，故得到所求恒等式。对于 $\lambda=0$，右边从 $0$ 积到无穷，贡献恰好为 $1$，无需另加。

2. 用式 (5.2)，将计数差分成周长项 $\frac{P}{2\pi}\sqrt{\Lambda}$ 与余项。周长项的积分为
   $$
   t\int_0^\infty e^{-t\Lambda}\frac{P}{2\pi}\sqrt{\Lambda}\,d\Lambda
   =\frac{P}{2\pi\sqrt t}\int_0^\infty e^{-z}\sqrt z\,dz
   =\frac{P}{4\sqrt{\pi t}}.
   $$
   最后一步由分部积分和高斯积分得到：$\int_0^\infty e^{-z}\sqrt z\,dz=\int_0^\infty e^{-x^2}\,dx=\sqrt\pi/2$。

   令 $x=\sqrt{\Lambda}$，定义 $r_L(x)=\tfrac12-\{Lx/\pi\}$。余项是 $r_a(x)+r_b(x)$。每个 $r_L$ 的周期为 $\pi/L$，一周期积分为零，故 $R_L(x)=\int_0^x r_L(u)\,du$ 有界：每个完整周期都不贡献积分，只剩不足一周期的一段。换元后，每个余项对热迹差的贡献为
   $$
   \int_0^\infty w_t(x)r_L(x)\,dx,\qquad
   w_t(x)=2txe^{-tx^2}.
   $$
   用 $R_L$ 分部积分。边界项为零，因为 $R_L$ 有界而 $w_t$ 在两端为零。积分的绝对值于是至多为 $\sup_{x\ge0}|R_L(x)|\int_0^\infty |w_t'(x)|\,dx$。函数 $w_t$ 先增后减，在 $x=1/\sqrt{2t}$ 达到最大值 $\sqrt{2t}\,e^{-1/2}$，所以导数绝对值的积分是该最大值的两倍。对 $L=a,b$ 分别使用此界，余项总贡献为 $O(\sqrt t)$。计数差的余项虽然不趋于零，经热权重积分后却不留下常数项。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解答。** 由定义 6.1，取测试函数 $v=u$，有 $a_\Omega(u,u)=\lambda$。令 $x=3y$，在二维中 $dx=9\,dy$。命题 6.3 证明中的弱导数换元给出 $\nabla w(x)=\frac13(\nabla u)(x/3)$，所以
$$
\begin{aligned}
\|w\|_{L^2(3\Omega)}^2 &=9\|u\|_{L^2(\Omega)}^2=9,\\
a_{3\Omega}(w,w)&=9\cdot\frac{1}{9}a_\Omega(u,u)=\lambda.
\end{aligned}
$$
未归一化的能量没有变，但平方范数变为九倍。归一化函数 $\widehat w=w/3$ 正是命题 6.3 中的 $U_3u$，故其特征值为 $\lambda/9$。

对局部积分作同样的换元，
$$
\int_{3A}|\widehat w|^2\,dx=\int_A |u|^2\,dy,\qquad
\int_{3A}|\nabla\widehat w|^2\,dx=\frac19\int_A|\nabla u|^2\,dy.
$$
两边的总平方范数都是 $1$。新区域的总能量是原来的 $1/9$，局部能量也乘了同一个因子，因此局部能量除以总能量所得的比例不变。这里 $\lambda>0$ 保证总能量可作分母。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解答。** 命题 1.4 给出的区间 Neumann 谱在 $I=(0,\pi)$ 上是 $n^2$，其中 $n=0,1,\ldots$。由命题 6.5 的计数公式，对 $\Lambda\ge0$，
$$
N_{I_r}^{\mathrm N}(\Lambda)
=N_I^{\mathrm N}(r^2\Lambda)
=1+\lfloor r\sqrt{\Lambda}\rfloor.
$$
阈值 $1$ 的读数给出 $2\le r<3$，阈值 $4$ 的读数给出 $5\le 2r<6$。两者取交集，得到 $5/2\le r<3$，且这个区间里的每个 $r$ 都符合两个读数。

在阈值 $4$ 处有跳跃，等价于 $4$ 恰好是一个特征值。由命题 6.3，这等价于有正整数 $n$ 满足 $n^2/r^2=4$，即 $2r=n$。区间 $[5,6)$ 中只有整数 $5$，所以此时唯一的解是 $r=5/2$。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解答。** 命题 6.5 把假设写成 $N_{\Omega_1}^B(\Lambda)\ge N_{r\Omega_2}^B(\Lambda)$。练习 5.4 的积分论证对任意这里的谱表都适用：每个非负 $\lambda_j$ 对计数的贡献是 $\mathbf 1_{[\lambda_j,\infty)}(\Lambda)$，乘 $te^{-t\Lambda}$ 积分恰为 $e^{-t\lambda_j}$，包括 $\lambda_j=0$。将非负项按单调收敛定理求和，得到 $Z^B(t)=t\int_0^\infty e^{-t\Lambda}N^B(\Lambda)\,d\Lambda$。于是积分保持计数的不等方向，再按命题 6.5 写回 $\Omega_2$ 的热时间即可。若某个阈值处严格，两个计数在该点右侧的一小段上都保持不变，因为紧嵌入给出的谱只有有限重数且不在有限阈值聚集。积分核处处为正，故每个正时间的热迹比较也严格。

反向不成立。取两张有限谱表 $A=(1,4)$ 和 $C=(2,3)$。若 $x=e^{-t}\in(0,1)$，则
$$
Z_A(t)-Z_C(t)=x+x^4-x^2-x^3=x(1-x)(1-x^2)>0.
$$
但在 $\Lambda=3$，$A$ 的计数是 $1$，$C$ 的计数是 $2$。这排除的是只凭热迹大小、对谱数列作形式推理得到逐点计数比较；没有声称这两张有限表来自某个有界区域。
</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解答。** 令 $m_0=N_\Omega^B(0)$，并记 $F(s)=Z_\Omega^B(s)$，$s>0$。由命题 6.5，所求方程是 $F(t_*/r^2)=h$。

先看 $F$ 的连续性。任取 $s_0>0$。在 $s\ge s_0$ 时，级数中第 $j$ 项不超过 $e^{-s_0\lambda_j^B(\Omega)}$，而这些上界的和有限。因此级数尾部可在整个 $[s_0,\infty)$ 上用同一个趋于零的上界控制，连续的部分和在该区间上一致收敛。由于 $s_0>0$ 任意，$F$ 在所有正时间上连续。又因为每项都不增，且离散谱表中至少有一个正特征值，对应项严格递减，所以 $F$ 严格递减。

当 $s\to\infty$ 时，零特征值各贡献 $1$，正特征值的每个对应项都趋于零。上面的统一尾项估计允许先截成有限和再取极限，因此 $F(s)\to m_0$。当 $s\downarrow0$ 时，对任意正整数 $J$，前 $J$ 项的和趋于 $J$，而 $F(s)$ 不小于这个部分和。由于 $J$ 可以任意大，$F(s)\to+\infty$。

最后，$r\mapsto t_*/r^2$ 连续、严格递减，并取遍所有正时间。因此 $r\mapsto F(t_*/r^2)$ 连续、严格递增，值域是 $(m_0,\infty)$。所求方程有解当且仅当 $h>m_0$，有解时 $r$ 唯一。$h=m_0$ 只对应 $r\downarrow0$ 时的极限，不对应任何正的伸缩倍率。

</div>


## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解答。** 取 $F=\operatorname{span}\{e_1,\ldots,e_{k-1}\}$。对所有垂直于 $F$ 的非零 $u\in V_B(\Omega)$，由式（7.1）有 $\mathcal R_\Omega(u)\ge\lambda_k$；取 $u=e_k$ 时取等。故所求上确界至少为 $\lambda_k$。

反过来，任取一个 $k-1$ 维 $F\subseteq L^2(\Omega)$，选它的一组基。与这些基向量正交给出 $k-1$ 个齐次线性约束，故在 $\operatorname{span}\{e_1,\ldots,e_k\}$ 中总能找到非零的 $u$ 满足全部约束。此 $u$ 在形式域中，且 $\mathcal R_\Omega(u)\le\lambda_k$，所以对任意 $F$ 内层下确界都不超过 $\lambda_k$。这些约束只使用 $L^2$ 内积，不对 $F$ 中的向量取能量或弱导数，因而无需 $F\subseteq V_B(\Omega)$。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解答。** 写 $s=L\sqrt{\Lambda}/\pi$。每个小区间的长度为 $L/m$，所以式（7.5）给出
$$
m\lfloor s/m\rfloor\le N_I^{\mathrm D}(\Lambda)\le m(1+\lfloor s/m\rfloor).
$$
原区间的实际计数为 $\lfloor s\rfloor$。写 $s/m=q+r$，其中 $q$ 是非负整数、$0\le r<1$，则实际计数减下界为 $\lfloor mr\rfloor$，可取 $0,1,\ldots,m-1$ 的每个值。因为 $s$ 随 $\Lambda\ge0$ 遍历所有非负实数，取 $r=j/m$ 即可实现第 $j$ 个值。上界减实际计数为 $m-\lfloor mr\rfloor$，恰取 $1,\ldots,m$。在恰好越过小区间本征值的阈值处也适用，因为用了包含等号的计数。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解答。** 两个小区间的并具有两个独立的常值零模态，正特征值从 $\pi^2$ 开始。长度为 $3$ 的区间只有一个零模态，其特征值为 $(n\pi/3)^2$，其中 $n$ 遍历非负整数。因此
$$
N_U^{\mathrm N}(0)=2,\qquad N_V^{\mathrm N}(0)=1.
$$
在 $\Lambda=4\pi^2/9<\pi^2$ 处，$U$ 仍只有两个零模态；$V$ 则包含 $n=0,1,2$ 三个模态，所以
$$
N_U^{\mathrm N}(4\pi^2/9)=2,\qquad N_V^{\mathrm N}(4\pi^2/9)=3.
$$
第一组说明 $U\subseteq V$ 不能保证 $N_U^{\mathrm N}\le N_V^{\mathrm N}$；第二组说明反向不等式也不是一般规律。同一次域包含在不同阈值下可以给出相反的计数大小关系。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解答。** $R$ 的弱 Dirichlet 特征值为 $\pi^2(m^2/4+n^2)$，其中 $m,n$ 是正整数。$G$ 则是两个开单位正方形的并。紧支撑光滑函数可以按这两个分支拆开，闭包中的能量和质量也相加，故 $G$ 的谱等于两个正方形的谱按重数合并。正方形的最低 Dirichlet 特征值是 $2\pi^2$，重数 $1$。

在 $\Lambda=5\pi^2/4$ 时，$R$ 只含对 $(m,n)=(1,1)$，所以 $N_R^{\mathrm D}=1$、$N_G^{\mathrm D}=0$。在 $\Lambda=2\pi^2$ 时，$R$ 恰允许 $(1,1),(2,1)$，而 $G$ 恰好包含两个最低正方形模态，故两边都等于 $2$。相差的线段虽然面积为零，却是在 $G$ 中新添的 Dirichlet 边界；定义 $H^1_0$ 时，用的是原开集上的紧支撑光滑函数，而不是仅凭 $L^2$ 的几乎处处等同来确定形式域。这次面积相同但谱不同。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解答。** 在第 $j$ 个小区间 $I_j$，长度记为 $L_j$。积分为零说明 $u|_{I_j}$ 垂直于 Neumann 的常值零模态。由弱谱的能量展开式（7.1）和区间首个正特征值，
$$
\int_{I_j}|u'|^2\,dx\ge(\pi/L_j)^2\int_{I_j}|u|^2\,dx
\ge(\pi/L_*)^2\int_{I_j}|u|^2\,dx.
$$
这些小区间覆盖原区间，除去有限个端点不改变积分；求和便给出所需估计。

若一个满足能量门槛 $\Lambda$ 的线性空间维数大于 $m$，就可在其中找到非零向量同时满足 $m$ 个小区间积分为零的线性约束。它的 Rayleigh 商至少为 $(\pi/L_*)^2$，这在 $\Lambda$ 严格小于该值时矛盾。用式（7.2）得 $N_I^{\mathrm N}(\Lambda)\le m$。等于门槛时结论一般不成立：若将长度 $mL_*$ 的区间等分成 $m$ 段，则在 $\Lambda=(\pi/L_*)^2$ 处，原区间的 Neumann 指标 $0,1,\ldots,m$ 全被计入，合计 $m+1$ 项。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解答。** 设 $S=(0,1)^2$，并令 $s=\sqrt{\Lambda}/\pi$（$\Lambda\ge0$）。在立方体的 Neumann 指标中，三个坐标全为正时与 Dirichlet 指标相同。恰有两个正坐标时，先选掉哪一个坐标，再在剩下两维数正整数对，共 $3N_S^{\mathrm D}(\Lambda)$ 项。恰有一个正坐标时共 $3\lfloor s\rfloor$ 项，三个坐标全零另有一项。所以
$$
N^{\mathrm N}(\Lambda)-N^{\mathrm D}(\Lambda)
=3N_S^{\mathrm D}(\Lambda)+3\lfloor s\rfloor+1
=\frac{3}{4\pi}\Lambda+O(\sqrt{\Lambda})\qquad(\Lambda\to\infty).
$$
其中用了命题 5.4 的正方形计数。命题 8.4 的积分公式分别用于两种热迹，差值就是 $t\int_0^\infty e^{-t\Lambda}(N^{\mathrm N}-N^{\mathrm D})(\Lambda)\,d\Lambda$。主项积分为 $3/(4\pi t)$；将误差在全区间上用 $O(1+\sqrt{\Lambda})$ 控制，再换元 $s=t\Lambda$，误差是 $O(1+t^{-1/2})$。故
$$
Z^{\mathrm N}(t)-Z^{\mathrm D}(t)=\frac{3}{4\pi t}+O(t^{-1/2})\qquad(t\downarrow0).
$$

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解答。** 按定理 8.2 的网格取内部格子和外覆盖格子。忽略格子面，$\Omega$ 内不落在内部格子中的点，到边界的距离至多为 $a\sqrt d$：该格子的闭包触到 $\Omega$ 外部，从点向那里连线，先到达的是 $\partial\Omega$。同样，外覆盖格子中的点若在 $\Omega$ 外，连到同一格内的 $\Omega$ 点，途中会穿过边界，因而到边界距离至多为 $a\sqrt d$。由假设（例如用半径 $2a\sqrt d$ 的开邻域覆盖等号处），
$$
|\Omega|-m_{\mathrm{in}}(a)a^d=O(a),\qquad
m_{\mathrm{out}}(a)a^d-|\Omega|=O(a).
$$
同时两种格子数都为 $O(a^{-d})$，因为所有这些格子都在一个固定有界盒内（取 $a$ 充分小）。

在 $a\sqrt{\Lambda}\ge1$ 时，把式（8.1）代入网格下界和式（8.3），两边的体积近似产生 $O(a\Lambda^{d/2})$，格点余项至多为
$$
O\big(a^{-d}(a\sqrt{\Lambda})^{d-1}\big)
=O\big(a^{-1}\Lambda^{(d-1)/2}\big).
$$
所以原计数与 $c_d|\Omega|\Lambda^{d/2}$ 的差绝对值不超过某个常数乘这两个量之和。取 $a=\Lambda^{-1/4}$，当 $\Lambda$ 大时满足 $2a\sqrt d<\delta_0$ 和 $a\sqrt{\Lambda}\ge1$，两项误差都为 $O(\Lambda^{d/2-1/4})$，所求成立。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解答。** 两矩形面积同为 $1$，而周长分别为 $4$ 和 $5$。由命题 5.7，两种边界下首项都是 $1/(4\pi t)$，因此 $Z_R^B(t)/Z_Q^B(t)\to1$。相减时面积项抵消，常数项 $1/4$ 也抵消，留下周长之差带来的项：
$$
Z_R^{\mathrm D}(t)-Z_Q^{\mathrm D}(t)
=-\frac{1}{8\sqrt{\pi t}}+O\big(t^{-1}e^{-1/(4t)}\big),\qquad
Z_R^{\mathrm N}(t)-Z_Q^{\mathrm N}(t)
=\frac{1}{8\sqrt{\pi t}}+O\big(t^{-1}e^{-1/(4t)}\big).
$$
乘以 $\sqrt t$ 后，两极限依次为 $-1/(8\sqrt{\pi})$ 与 $1/(8\sqrt{\pi})$。热迹之比趋于一，并不等价于热迹之差趋于零。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解答。** 三个开单位正方形的左下角分别为 $(0,0),(1,0),(0,1)$，在 $\Omega$ 内两两不交，且只漏掉若干零测线段。阈值 $2\pi^2$ 处，单位正方形的 Dirichlet 计数为 $1$（只含 $(1,1)$），Neumann 计数为 $4$（另含 $(0,0),(1,0),(0,1)$）。由式（7.5），
$$
3\le N_\Omega^{\mathrm D}(2\pi^2)\le N_\Omega^{\mathrm N}(2\pi^2)\le12.
$$
再用 $\Omega\subseteq(0,2)^2$，命题 7.3 给出 $N_\Omega^{\mathrm D}(2\pi^2)\le N_{(0,2)^2}^{\mathrm D}(2\pi^2)$。大正方形允许满足 $m^2+n^2\le8$ 的正整数对，恰为 $(1,1),(1,2),(2,1),(2,2)$ 四个。因此 Dirichlet 的上界可缩至 $4$；这个论证仍不声称给出了 L 形域的精确有限计数。

三个小正方形的总面积为 $3$，推论 8.3 给出两种计数均为 $\sim 3\Lambda/(4\pi)$；推论 8.5 给出两种热迹均为 $\sim 3/(4\pi t)$。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解答。** 给定 $0<\eta<1$，令 $\Lambda_j^\pm=(1\pm\eta)(j/C)^{1/\alpha}$。由计数渐近，
$$
\frac{N(\Lambda_j^-)}{j}\longrightarrow (1-\eta)^\alpha<1,
\qquad
\frac{N(\Lambda_j^+)}{j}\longrightarrow (1+\eta)^\alpha>1.
$$
所以大 $j$ 时 $N(\Lambda_j^-)<j\le N(\Lambda_j^+)$，由计数定义得 $\Lambda_j^-<\lambda_j\le\Lambda_j^+$。这一推理只用了按重数排列，未假定特征值互异。让 $\eta\downarrow0$，得 $\lambda_j\sim(j/C)^{1/\alpha}$。在定理 8.2 里 $C=c_d|\Omega|$、$\alpha=d/2$，所以
$$
\lambda_j^{\mathrm D}(\Omega)\sim
\left(\frac{(2\pi)^d j}{\omega_d|\Omega|}\right)^{2/d}.
$$

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解答。** 设第一、二坐标波数分别为 $a,b\in\mathbb Z$。由式（9.2），特征值除以 $\pi^2$ 后是 $a^2+4b^2$。在门槛 $5$ 内，若 $b=0$，可取 $a=0,\pm1,\pm2$；若 $b=\pm1$，可取 $a=0,\pm1$；$|b|\ge2$ 时第二项已经超过 $5$。因此完整的非负层次到这个门槛为
$$
\begin{array}{c|cccc}
\lambda/\pi^2 & 0 & 1 & 4 & 5\\
\hline
\text{重数}&1&2&4&4
\end{array}
$$
其中 $4$ 一层由 $(\pm2,0)$ 和 $(0,\pm1)$ 共同贡献，$5$ 一层是四个独立的符号组合 $(\pm1,\pm1)$。故所求的三个正值是 $\pi^2,4\pi^2,5\pi^2$，阈值计数为 $1+2+4+4=11$。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解答。** 取 $\widetilde T$ 的基本矩形并沿第一坐标切成 $q$ 个长为 $L_1$ 的基本块。每一块上 $f\circ p$ 的平方积分都等于 $\|f\|_{L^2(T_{\mathbf L})}^2$，所以乘 $q^{-1/2}$ 得等距。像在平移 $L_1$ 下不变。

$\widetilde T$ 上波数为 $\widetilde{\mathbf n}$ 的归一模态在此平移下乘以 $\exp(2\pi i\widetilde n_1/q)$。取任意不变函数的 Fourier 系数，可见只有 $\widetilde n_1\in q\mathbb Z$ 的模态能出现；反过来，这些模态都不变。取 $n_1=\widetilde n_1/q$、$n_j=\widetilde n_j$（$j\ge2$），该模态恰为原环面对应归一模态拉回后乘 $q^{-1/2}$。于是这些模态的闭线性包恰为等距映射的像，得酉同构。频率的第一分量 $2\pi\widetilde n_1/(qL_1)$ 等于 $2\pi n_1/L_1$，其余分量也不变；所以挑出上述波数后，含重数的谱就是原环面谱，而不是将 $\widetilde T$ 的所有谱值等比例缩放。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解答。** 记 $c_{\mathbf n}=\langle u,e_{\mathbf n}\rangle$。零均值即 $c_0=0$。对周期坐标分部积分给出 $\partial_{x_j}u$ 的系数为 $i(\boldsymbol{\xi}_{\mathbf n})_j c_{\mathbf n}$。分别使用 Parseval 再对 $j$ 求和：
$$
\int |u|^2=\sum_{\mathbf n\ne0}|c_{\mathbf n}|^2,\qquad
\int |\operatorname{grad}u|^2=
\sum_{\mathbf n\ne0}|\boldsymbol{\xi}_{\mathbf n}|^2|c_{\mathbf n}|^2.
$$
每个非零波数的特征值至少为 $(2\pi/L_{\max})^2$，给出所需不等式。选一个达到最长周期的坐标并令 $u(x)=\cos(2\pi x_j/L_{\max})$，便达到等号，所以系数不可减小。

等号当且仅当所有非首层正特征值的系数为零（允许零函数），因为将不等式两边相减后各项非负。实函数因此是在各达到最长周期的坐标上取相应余弦、正弦的实线性组合。复函数也可用这些正弦、余弦的复线性组合，或对这批坐标的正负波数分别取独立复系数。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解答。** 用式（9.4）的第二行在对角线上积分，括号内的量为 $\sum_{\mathbf m\ne0}e^{-|\mathbf L\mathbf m|^2/(4t)}$，故乘上前面的因子后，每项变为
$$
\exp\big(-(|\mathbf L\mathbf m|^2-L_{\min}^2)/(4t)\big).
$$
对固定的 $\mathbf m\ne0$，在 $t\downarrow0$ 时极限是 $1$ 当且仅当 $|\mathbf L\mathbf m|^2=L_{\min}^2$，否则为零。可按推论 9.5 的证明固定 $t_0>0$，用 $t=t_0$ 的对应级数作可求和上界，所以控制收敛允许逐项取极限。等号意味着只有一个非零分量，该分量为 $\pm1$ 且对应周期最短。等号项数是 $2r_{\min}$，这就是所求极限。单说指数阶只证明归一后有界，没有分离出这一批最短位移的贡献。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解答。** 令 $\lambda_{\mathrm{gap}}$ 是从完整谱表读出的最小正值。由定理 9.2，较大的周期是 $L_{\max}=2\pi/\sqrt{\lambda_{\mathrm{gap}}}$。命题 9.3 又给
$$
V=4\pi\lim_{\Lambda\to\infty}\frac{N_{T_{\mathbf L}}(\Lambda)}{\Lambda}
$$
（此处 $\omega_2=\pi$）。因此另一周期必是 $V/L_{\max}$，无序对被唯一确定，包括两个周期相等的情况。但只知道 Weyl 首项，仅能确定乘积。例如 $(1,1)$ 和 $(2,1/2)$ 都有面积 $1$，而周期无序对不同。这个结论只针对二维矩形平直环面这一族，不是任意紧曲面的等谱判据。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 解答。** 在 $\mathbb R^{d+1}$ 中，$\Delta_{\rm E}x_1^2=2$、$\Delta_{\rm E}|x|^2=2(d+1)$，所以 $H_2=x_1^2-|x|^2/(d+1)$ 齐次二次且调和。限制到球面，
$$
x_1^2=\frac{R^2}{d+1}+H_2|_{S_R^d},
\qquad
A_R(H_2|_{S_R^d})=\frac{2(d+1)}{R^2}H_2|_{S_R^d}.
$$
二阶部分的零点正是 $x_1=\pm R/\sqrt{d+1}$ 与球面的交。两张平行超平面都不经过原点，各切出半径为 $R\sqrt{d/(d+1)}$ 的 $(d-1)$ 维小球面。大球面应由过原点的超平面切出，故这里是两张不同的小球面，不是一张大球面。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 解答。** 二球面第 $\ell$ 阶重数是 $2\ell+1$，加到第 $k$ 阶的总项数为 $\sum_{\ell=0}^k(2\ell+1)=(k+1)^2$。因此第 $j$ 项的次数 $k$ 是满足 $j\le(k+1)^2$ 的最小非负整数，即 $k=\lceil\sqrt j\rceil-1$（等价于 $k^2<j\le(k+1)^2$）。所以
$$
\mu_j=\frac{(\lceil\sqrt j\rceil-1)\lceil\sqrt j\rceil}{R^2}.
$$
第 $25$ 项还在第四阶，等于 $20/R^2$；第 $26$ 项已经是第五阶，等于 $30/R^2$。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 解答。** 对球面上的方程积分，左边为零，因为常数是零模态，也可直接用分部积分。右边的 $x_1$、$x_1^2-R^2/(d+1)$ 分别是特征值为 $d/R^2$、$2(d+1)/R^2$ 的振型，两者都和常数正交。因此可解必有 $c=0$。此时逐模态除以相应的正特征值，得到光滑的零均值解
$$
u(x)=\frac{aR^2}{d}\,x_1+
\frac{bR^2}{2(d+1)}\left(x_1^2-\frac{R^2}{d+1}\right).
$$
若两个零均值光滑解之差为 $w$，则 $A_Rw=0$，分部积分给 $\int|\operatorname{grad}w|^2=0$。光滑性使梯度处处为零，球面连通使 $w$ 为常数；零均值迫使该常数为零。若不要求零均值，所有解都是上述解加任意常数。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 解答。** 同一特征空间内更换正交归一基，相当于对各基函数在点 $x$ 的值列乘一个酉矩阵，不改变这列数的平方范数。因此 $J_\ell(x)=\sum_\nu|Y_{\ell,\nu}(x)|^2$ 与基的选择无关。任一正交变换 $U$ 作用在球面上保持体积；把基函数与 $U$ 复合后仍是同阶球谐函数，因为对应齐次多项式复合后次数、调和性都保持。因此复合后得到同一空间的正交归一基，推出 $J_\ell(Ux)=J_\ell(x)$。正交群在球面上传递，故 $J_\ell$ 为常数。积分等于 $m_\ell$，于是常数为 $m_\ell/\operatorname{Vol}(S_R^d)$。最后对 $P_\ell(x,y)$ 的有限和使用 Cauchy–Schwarz，得 $|P_\ell(x,y)|\le\sqrt{J_\ell(x)J_\ell(y)}$，恰为所需上界。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 解答。** 等面积给 $L^2=4\pi R^2$。由定理 9.2，环面的第一正值为 $4\pi^2/L^2=\pi/R^2$，有两个等长坐标，所以重数为 $4$。由定理 10.3，球面的第一正值在 $\ell=1$，为 $2/R^2$，重数为 $3$。因此球面的第一正值较小。

由式（9.5），
$$
Z_{T_{(L,L)}}(t)
=\frac{R^2}{t}+O\!\left(t^{-1}e^{-L^2/(4t)}\right)
=\frac{R^2}{t}+o(1).
$$
由式（10.7），球面热迹等于 $R^2/t+1/3+O(t/R^2)$。短时差的极限因而为 $1/3$，虽然两者的体积首项完全一样。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 解答。** 在第 $j$ 格 $(j/m,(j+1)/m)$ 上，$k\ne0$ 时逐格积分给
$$
(A_mf_k)(x)=e^{2\pi i k(j+1/2)/m}\,\frac{\sin(\pi k/m)}{\pi k/m}.
$$
故平方范数是 $\left(\frac{\sin(\pi k/m)}{\pi k/m}\right)^2$；$k=0$ 时按连续极限读为 $1$。逐格平均为到格常值空间的正交投影，因为误差在每格上的积分为零，所以平方误差是 $1-\|A_mf_k\|_2^2$。对固定非零 $k$，用 $\sin t/t=1-t^2/6+O(t^4)$ 得
$$
m^2\|f_k-A_mf_k\|_2^2
=m^2\bigl((\pi k/m)^2/3+O(m^{-4})\bigr)\longrightarrow \pi^2 k^2/3.
$$
这显示 (11.2) 的一阶范数逼近，在这种固定光滑输入上已可出现非零的一阶误差常数。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 解答。** 对 $a>0$，$a\langle u,v\rangle_2+\mathcal E(u,v)$ 是与原 $H^1$ 范数等价的内积，所以对应方程由 Riesz 定理唯一可解。取本征函数为输入，弱本征方程给 $K_a e_j=(a+\lambda_j)^{-1}e_j$。由于本征基完备，$K_a$ 的范数是乘子的上确界 $1/a$，在非零的常数模态达到。逐项相减，
$$
(a+\lambda_j)^{-1}-(b+\lambda_j)^{-1}
=(b-a)(a+\lambda_j)^{-1}(b+\lambda_j)^{-1}.
$$
这在基上即所需算子恒等式，由两个算子有界推广到 $L^2$。差的范数为 $|b-a|/(ab)$：这是全部乘子绝对值的上界，且同样在零模态达到。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 解答。** 写 $f_j=\langle f,e_j\rangle_2$，假设等价于 $f_j=0$ 对 $j<c$ 成立。按正本征系数定义
$$
u=\sum_{j\ge c}\frac{f_j}{\lambda_j}e_j.
$$
因为 $(1+\lambda_j)/\lambda_j^2\le\lambda_c^{-2}+\lambda_c^{-1}$，由 (11.4) 此级数收敛于 $H^1$。它的零模态为零，且本征方程给 $\mathcal E(u,v)=\sum_{j\ge c} f_j\langle v,e_j\rangle_2=\langle f,v\rangle_2$；第一等式可先对有限和计算，再使用 $H^1$ 收敛。若有另一归一化解，两解之差取自身测试会得零能量，且所有零模态已清除，故差为零。由 Parseval 和 (11.4)，
$$
\|u\|_2\le\lambda_c^{-1}\|f\|_2,\qquad
\|\nabla u\|_2\le\lambda_c^{-1/2}\|f\|_2.
$$
$f$ 取首个正本征函数时，两界均取到。若某分支上平均不为零，以该分支的常值指标函数测试时，左边梯度能量配对为零而右边非零，故不存在弱解。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 解答。** 写 $\widetilde g=r^2g$。在坐标中行列式乘 $r^{2d}$，故 $\mathrm dV_{\widetilde g}=r^d\mathrm dV_g$，内积 $\langle u,v\rangle_{L^2(\widetilde g)}=r^d\langle u,v\rangle_{L^2(g)}$。另一方面，梯度由 $\widetilde g(\nabla_{\widetilde g}u,W)=\mathrm du(W)$ 定义，故 $\nabla_{\widetilde g}u=r^{-2}\nabla_gu$；二者的梯度内积缩放 $r^{-2}$，配体积后 $\mathcal E_{\widetilde g}=r^{d-2}\mathcal E_g$。弱方程的比值中 $r^d$ 消去，只留下 $r^{-2}$，因此 $\lambda_j(\widetilde g)=r^{-2}\lambda_j(g)$。新的归一振型为 $r^{-d/2}e_j$，仍然完备，因为两个 $L^2$ 范数只差一个固定的正因子。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 解答。** 用 (11.4) 比较被删模式的平方和，
$$
\|u-P_{\le\Lambda}u\|_2^2
=\sum_{\lambda_j>\Lambda}|u_j|^2
\le(1+\lambda_*)^{-1}\sum_{\lambda_j>\Lambda}(1+\lambda_j)|u_j|^2.
$$
在 $H^1$ 单位球上最佳上界是 $(1+\lambda_*)^{-1/2}$，由一个首个被删的归一 $e_j$ 缩成 $(1+\lambda_*)^{-1/2}e_j$ 取到。若仅知 $L^2$ 范数不超过一，正交投影的余项是收缩，所以上界为一，而任一被删的归一本征函数取到一。只限制无权范数时，不能期待用有限个本征函数在整个单位球上一致逼近。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 解答。** 先在光滑函数上比较。两度量的体积密度之比介于 $a^d,b^d$，因为 $g$-正交基下 $\widetilde g$ 的特征值介于 $a^2,b^2$；逆度量让余切向量的平方范数之比介于 $b^{-2},a^{-2}$。所以
$$
a^d\|u\|_{2,g}^2\le\|u\|_{2,\widetilde g}^2\le b^d\|u\|_{2,g}^2,\qquad
a^d b^{-2}\mathcal E_g(u,u)\le\mathcal E_{\widetilde g}(u,u)
\le b^d a^{-2}\mathcal E_g(u,u).
$$
两个 $H^1$ 范数等价，因此这两组界在相同的完备化上成立。对非零 $u$ 将相应上下界相除，得到 Rayleigh 商的不等式。

对一个度量，$\lambda_j=\inf_{\dim V=j+1}\sup_{0\ne u\in V}\mathcal E(u,u)/\|u\|_2^2$：取前 $j+1$ 个本征函数的张成空间给上界，任一同维空间都有一个非零向量与最前 $j$ 个本征函数正交，(11.4) 给其 Rayleigh 商至少 $\lambda_j$。因此变分空间相同，比较每一空间中的上确界再取下确界，即给题设本征值界。若 $a=b=r$，两个系数都是 $r^{-2}$，正好得到精确缩放。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 解答。** 在正本征空间上，$(I-P_0)H_t$ 的乘子是 $e^{-t\lambda_j}$，零模态被去掉，故算子范数为 $e^{-t\lambda_c}$，由首个正本征函数达到。梯度输出的平方范数由能量 Parseval 给出，等于 $\sum_j\lambda_j e^{-2t\lambda_j}|f_j|^2$。对 $t\ge1/(2\lambda_c)$，函数 $r e^{-2tr}$ 在 $r\ge\lambda_c$ 上不增，所以最大模态读数为 $\lambda_c e^{-2t\lambda_c}$；范数即 $\sqrt{\lambda_c}\,e^{-t\lambda_c}$。

热迹中零值贡献 $c$，首个正值贡献 $m_c e^{-t\lambda_c}$。乘 $e^{t\lambda_c}$ 后，其余正值在 $t\ge1$ 的总和可由
$$
e^{-(t-1)(\lambda_{c+m_c}-\lambda_c)}\,e^{\lambda_c} Z_g(1)
$$
控制，因为每个剩余特征值至少为 $\lambda_{c+m_c}>\lambda_c$，而在 $t=1$ 的整个热迹有限。故余项趋零，所求极限恰为 $m_c$。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 解答。** 对平方可积核 $A(x,y),B(y,z)$，Fubini 给几乎所有 $x,z$ 上两个切片均平方可积，于是
$$
\left|\int A(x,y)B(y,z)\,\mathrm dV(y)\right|^2
\le \left(\int |A(x,y)|^2\,\mathrm dV(y)\right)
    \left(\int |B(y,z)|^2\,\mathrm dV(y)\right).
$$
再对 $x,z$ 积分，得乘积积分的 $L^2$ 范数至多 $\|A\|_2\|B\|_2$。对于 $K_s,K_t$ 的有限谱截断，按 $y$ 中的正交性，积分只留下匹配的指标，且乘子准确合并为 $e^{-(s+t)\lambda_j}$。令两个截断同时趋于全部本征系，乘积积分由上述有界性及 (12.4) 传极限，所以等式在 $L^2(M\times M)$ 成立。乘积空间中几乎处处的等式不保证在零测集 $\{z=x\}$ 上成立；若要读对角总量，可按定理 12.4 用半时核的切片平方，而不是随意挑代表后代入。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 解答。** 在长度 $L$ 的圆上，常数归一函数为 $L^{-1/2}$，对每个 $n\ge1$，一对归一函数为 $\sqrt{2/L}\cos(2\pi nx/L)$ 和 $\sqrt{2/L}\sin(2\pi nx/L)$，共用特征值 $(2\pi n/L)^2$。这一对的平方值之和为 $2/L$，加上常数的平方值为 $1/L$，因此
$$
b_t(x)=\frac1L+\sum_{n\ge1}e^{-t(2\pi n/L)^2}\frac2L
=\frac{Z_g(t)}L .
$$
两个不交圆上的本征函数可分别支撑在一个分支上，所以在第 $i$ 个分支，$b_t$ 只是第 $i$ 个圆的读数，长时仅零模态留下常数 $1/L_i$。整个两分支空间的平均极限为 $2/(L_1+L_2)$，除非两圆长度相等，否则两处的局部常数不会和这个平均一致。这对应两个零模态的独立分布。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 解答。** 对第一张谱表，$N(\Lambda)=\lfloor\Lambda^{d/2}\rfloor$（$\Lambda\ge0$），第二张为 $\lfloor(\Lambda/2)^{d/2}\rfloor$，故两者有相同的计数阶。缩放关系给 $\widetilde Z(t)=Z(2t)$。设 $h=t^{d/2}$、$G(s)=e^{-s^{2/d}}$，则第一张谱表的归一热迹为
$$
t^{d/2}Z(t)=h\sum_{n=1}^{\infty}G(nh).
$$
因 $G$ 单调不增，这个和被 $\int_h^\infty G(s)\,\mathrm ds$ 与 $\int_0^\infty G(s)\,\mathrm ds$ 夹住，故趋于后者。以 $r=s^{2/d}$ 换元，所得积分为 $\frac d2\Gamma(d/2)=\Gamma(1+d/2)$。第二张的极限是 $2^{-d/2}\Gamma(1+d/2)$。同样的幂次并不能区分这两个常数；弄清真正 Weyl 主系数必须保留尖锐的局部几何信息，而不能只用带未知上下常数的 (12.1)。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**解。** 在每个 $e_j$ 上，算子乘以 $(1+\lambda_j)^r e^{-t\lambda_j}$。Parseval 给范数上界为这些数的上确界，单取相应的单位本征函数给反向，故这就是精确谱表达。若放宽 $\lambda\ge0$，对数的导数是 $r/(1+\lambda)-t$，严格递减。$t\ge r$ 时最大在 $\lambda=0$，界为 $1$；$0<t<r$ 时最大在 $\lambda=r/t-1$，界为 $(r/t)^r e^{t-r}$。当 $t\ge r$，常数本征函数取得 $1$；其余情形连续最大点不必出现在真谱表上，因此不能把这个显式上界一律写成原算子的精确值。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**解。** 等距变换保持体积及梯度内积，故在弱形式中保持 Laplace 算子，作用 $f\mapsto f\circ\Phi$ 与 $H_t$ 交换。对任一连续 $f$ 使用核表示并以 $\Phi$ 换元，得到 $k(t,\Phi x,\Phi y)$ 和 $k(t,x,y)$ 给同一个算子；二者都是连续函数，由唯一性便处处相等。若等距群在 $M$ 上传递，则对角读数为某常数。对角积分是 $Z_g(t)$，故常数恰为 $Z_g(t)/\operatorname{vol}(M)$。平直环面的平移群传递，其 Fourier 热核的对角项确实与位置无关，每项为体积倒数乘相应热乘子，与这个一般论证一致。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解。** 写 $a_j=\langle f,e_j\rangle$，差商的第 $j$ 项为 $a_j(e^{-t\lambda_j}-1)e_j/t$。每个固定乘子趋于 $-\lambda_j$；且对 $t>0$，由 $0\le1-e^{-s}\le s$ 得其绝对值不超过 $\lambda_j$。光滑初值的系数满足命题 13.3 中的任意幂次衰减，再用 (13.2) 及多项式谱可和性，得到 $\sum_j|a_j|\lambda_j\|e_j\|_{C^k}<\infty$。可在 $C^k$ 中逐项取极限，得到 $\sum_j-\lambda_j a_j e_j$。其 $L^2$ 读数正是 $\Delta_g f$，连续代表又唯一，所以极限就是所宣称的函数。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**解。** $L^2(M)$ 是各分支的正交直和，能量型与弱 Laplace 算子分块，所以可取每个本征函数只支撑于一个分支的正交基。若 $x,y$ 不同分支，则 (13.3) 每一项都为零。零本征函数可取 $e_{0,\ell}=\mathbf1_{M_\ell}/\sqrt{\operatorname{vol}(M_\ell)}$。故零模核在同一分支上为 $1/\operatorname{vol}(M_\ell)$，不同分支之间为零。设 $\lambda_*>0$ 是所有分支的最小正本征值。正模态余项对 $t\ge1$ 的一致范数至多
$$
e^{-(t-1)\lambda_*}\sum_{\lambda_j>0} e^{-\lambda_j}\|e_j\|_\infty^2.
$$
这个和由 (13.2) 和热迹有界，因此给一致指数衰减与所需极限。总体积倒数只适用于连通的情形。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**解。** 固定 $t,x$，$k(t,x,y)\mathrm dV_g(y)$ 是一个概率测度。对常数 $1$ 与 $f$ 用 Cauchy–Schwarz，即 $(\int f\,k)^2\le\int f^2k$。$H_t$ 保持常数，且 $f-\bar f$ 与零模态正交。对展开 $f-\bar f=\sum_{j\ge1}b_j e_j$，Parseval 给
$$
\|H_tf-\bar f\|_2^2=\sum_{j\ge1}e^{-2t\lambda_j}|b_j|^2
\le e^{-2t\lambda_1}\sum_{j\ge1}|b_j|^2 .
$$
当 $t>0$，后一个不等式等号当且仅当 $f-\bar f$ 属于 $\lambda_1$ 本征空间（包括零）。前一个点态不等式的等号条件是 $f$ 在给定核概率测度下几乎处处常值，和谱隙等号不是同一件事。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解。** 在欧氏高斯读数下，(14.4) 两边取对数、约掉 $d/2$ 倍的 $\log(t/s)$ 后，左边减右边是
$$
-\frac{|x|^2}{4s}+\frac{|y|^2}{4t}-\frac{|y-x|^2}{4(t-s)}
=-\frac{|t x-s y|^2}{4st(t-s)}.
$$
分母正，故此数非正，得到 Harnack 比较。等号恰在 $t x=s y$，即 $x/s=y/t$ 时成立。这个等号对应连接两点的匀速线同时满足完成平方要求的速度 $\dot\gamma=\gamma(\tau)/\tau$。若初始高斯不是以原点为中心，只需将 $x,y$ 同时平移到该中心的相对坐标。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解。** $u$ 满足 $u_t=u_{\theta\theta}$，且 $u\ge1-a>0$。在 $\theta=0,\pi$，空间一阶导数为零，而 $u_t=-a e^{-t}\cos\theta$。因此两点的读数依次为
$$
\frac{a e^{-t}}{1+a e^{-t}},\qquad -\frac{a e^{-t}}{1-a e^{-t}} .
$$
第二个为负，当然不超过 $1/(2t)$。第一个乘以 $t$ 后至多 $a t e^{-t}\le a/e<1/2$；最后用 $t e^{-t}$ 在 $t=1$ 处最大。这直接核对了一维 Li–Yau 估计在两个极值点的结果，而未假设对数温度本身满足线性热方程。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解。** 对热解 $u(\tau,z)=k(\tau,x,z)$，将 (14.4) 应用于 $(t,x)$ 和 $(t+R^2,z)$。若 $z\in B(x,R)$，距离指数至多 $R^2/(4R^2)=1/4$，所以
$$
k(t,x,x)\le e^{1/4}\left(1+\frac{R^2}{t}\right)^{d/2}k(t+R^2,x,z).
$$
沿 $B(x,R)$ 积分，使用后一核遍全空间的积分为 $1$，得
$$
k(t,x,x)\le
\frac{e^{1/4}(1+R^2/t)^{d/2}}{\operatorname{vol}B(x,R)}.
$$
$R=\sqrt t$ 时恢复 (14.5)。选较大半径虽然让分母体积增大，也同时提高时间比，故不能只根据球体积大小判断哪个界较好。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解。** 新 Laplace 变为 $\widetilde\Delta=c^{-2}\Delta$，体积元乘 $c^d$，所以对同一个初值有 $\widetilde H_t f=H_{t/c^2}f$。在两边核积分中换体积，读出 $\widetilde k(t,x,y)=c^{-d}k(t/c^2,x,y)$。对相应解 $\widetilde u(t,x)=u(t/c^2,x)$（若取核还额外乘固定因子 $c^{-d}$，对数导数不受影响），空间梯度的平方范数乘 $c^{-2}$，时间导数也乘 $c^{-2}$，故左端是 $c^{-2}$ 倍的原读数在时间 $t/c^2$ 的值；右端相应为 $c^{-2}d/(2(t/c^2))=d/(2t)$。距离乘 $c$，得到
$$
\frac{\widetilde d(x,y)^2}{4(t-s)}
=\frac{d_g(x,y)^2}{4(t/c^2-s/c^2)},
$$
且时间比不变，因而 (14.4) 的整项缩放相容。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解。** 由命题 14.5，$k(t,x,y)>0$ 对固定的任意 $t>0$、$x,y$ 成立。连续非负 $f$ 不恒零，故在某个非空开集上严格正；该开集有正体积。积分 $H_tf(x)=\int k(t,x,y)f(y)\,\mathrm dV_g(y)$ 中这一部分正，其余非负，所以对每个 $x$ 都正。若去掉连通性，跨分支的核为零，例如在一分支给正温度、在另一分支给零温度，则第二分支仍为零。逐个应用同一论证可得：初值不恒零的每个分支在正时间处处正；任何初值恒零的分支在所有时间保持零。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**1.** $Z(t)=\sum_{k\ge1}e^{-tk}=1/(e^t-1)$，所以 $tZ(t)\to1$。定理取 $\alpha=1,A=1$，得 $N(R)\sim R$，与精确值 $\lfloor R\rfloor$ 一致。添上零谱点的七重质量后，$Z(t)$ 和 $N(R)$ 各增加七（后者对 $R\ge0$）；两个主项均不变。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**2.** $N(R)=\lfloor\sqrt R\rfloor$，取 $C=1,\alpha=1/2$，得 $Z(t)\sim\Gamma(3/2)t^{-1/2}=(\sqrt\pi/2)t^{-1/2}$。直接令 $h=\sqrt t$，$hZ(t)=h\sum_{k\ge1}e^{-(kh)^2}$。被求和函数正且单调递减，这个右端点和与 $\int_0^\infty e^{-x^2}\,dx$ 的差不超过 $h$，于是给回同一常数。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**3.** 合并时正测度和其热迹直接相加。若 $\alpha_1>\alpha_2$，第二个热迹是第一个的低阶量，合谱主项为 $A_1t^{-\alpha_1}$，故计数主项 $A_1R^{\alpha_1}/\Gamma(\alpha_1+1)$。若 $\alpha_1=\alpha_2=\alpha$，则热迹主项系数相加，计数主项为 $(A_1+A_2)R^\alpha/\Gamma(\alpha+1)$。同一个特征值在两个系统都有时按重数相加，不只算一次。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**4.** 同谱给相同热迹；二维平直环面已知 $\lim_{t\downarrow0}tZ(t)=\operatorname{Area}/(4\pi)$，所以面积相同。题给极限意味着面积 $3$。由 $\alpha=1$、$\Gamma(2)=1$，计数的 $N(R)/R$ 也趋于 $3/(4\pi)$。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**5.** 直接积分给
$$
N(R)=R^2-R\cos R+\sin R\sim R^2.
$$
振荡部分大小至多 $R+1$，相对二次主项趋于零。由定理，$Z(t)\sim\Gamma(3)t^{-2}=2t^{-2}$。也可直接核对：$\int_0^\infty e^{-tx}\sin x\,dx=1/(1+t^2)$，对 $t>0$ 求负导数得 $x\sin x$ 项的变换 $2t/(1+t^2)^2$，只贡献 $O(t)$。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**1.** 令 $m=\lfloor R\rfloor$、$\eta=R-m$。有
$$
\mathcal R_1(R)=\sum_{k=1}^m(R-k)=mR-\frac{m(m+1)}2
=\frac12R^2-\frac12R+\frac12\eta(1-\eta).
$$
当 $R$ 本身是整数，$k=R$ 的因子为零；包括或不包括这一项都不改变 Riesz 平均。但原来的 $N(R)$ 按约定确实包含它。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**2.** 平方数谱有 $C=1,\alpha=1/2$，定理 16.1 令 $\sigma=2$ 得常数
$$
\frac{\Gamma(3/2)\Gamma(3)}{\Gamma(7/2)}=\frac8{15},
$$
故主项 $(8/15)R^{5/2}$。直接除以 $R^{5/2}$ 得 $\frac1{\sqrt R}\sum_{1\le k\le \sqrt R}(1-(k/\sqrt R)^2)^2$，趋于 $\int_0^1(1-x^2)^2\,dx=1-2/3+1/5=8/15$。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**3.** 热迹是 $e^{-bt}/(e^t-1)=t^{-1}-(b+1/2)+O(t)$。对充分大的 $R$，一阶 Riesz 平均是整数谱在阈值 $R-b$ 的平均，所以
$$
\mathcal R_1(R)=\tfrac12(R-b)^2-\tfrac12(R-b)+O(1)
=\tfrac12R^2-(b+1/2)R+O(1).
$$
此时 $N(R)=\lfloor R-b\rfloor$，故 $N(R)-R=-b-\{R-b\}$，沿 $R=b+m$ 和 $R=b+m+1/2$ 取到不同极限，依旧没有常数第二项。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**4.** 对充分大的 $R$，增量为 $\sum_j(R-a_j)^\sigma$。用固定 $a_j$ 下的 Taylor 式 $(1-a_j/R)^\sigma=1-\sigma a_j/R+O(R^{-2})$，得
$$
mR^\sigma-\sigma\left(\sum_j a_j\right)R^{\sigma-1}+O(R^{\sigma-2}).
$$
因为 $\alpha>0$，这最多是 $O(R^\sigma)=o(R^{\alpha+\sigma})$；相应的未平均计数只增加有限常数 $m$。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**5.** 两套谱分别贡献 $\lfloor R^2\rfloor,\lfloor3R\rfloor$，所以 $N(R)=R^2+3R+O(1)$；重合的谱点在两项中各计一次。由 $\mathcal R_1(R)=\int_0^R N(s)\,ds$，
$$
\mathcal R_1(R)=\tfrac13R^3+\tfrac32R^2+O(R).
$$
余项界可直接取 $2R$，因为两个向下取整的误差绝对值各不超过一。

</div>


## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解。** $d$ 维体积乘 $c^d$，$(d-1)$ 维边界面积乘 $c^{d-1}$。半体积的限制不变，所以每个比值变为原来的 $1/c$，即 $\tilde h=h/c$。另一方面 $\Delta_{\tilde g}=c^{-2}\Delta_g$，或直接从 Rayleigh 商的梯度与体积量纲得到 $\tilde\lambda_1=c^{-2}\lambda_1$。因此下界两侧都乘 $c^{-2}$。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解。** 一个周期正负各占半段，故零是中位数。换元 $\theta=2\pi x/L$，有 $\int_0^L|u|dx=(L/(2\pi))\int_0^{2\pi}|\sin\theta|d\theta=2L/\pi$。导数的因子 $2\pi/L$ 和换元抵消，故 $\int_0^L|u'|dx=4$。两者相除为 $2\pi/L>4/L=h$。最佳系数是对全部测试函数比值取下确界，不能由一个未取等的光滑函数得出；近似半圆弧的指标函数才可使比值趋于 $h$。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解。** 取非零 $u\in C_c^\infty(\Omega)$，令 $g=|u|$。它的每个正超水平集都紧含于 $\Omega$，且对几乎每个阈值有光滑边界（同时用 $u$ 的正、负正则值）。以 $h_\Omega$ 代入（17.2）并对 $g^2$ 使用，得到 $h_\Omega\|u\|_2^2\le2\|u\|_2\|\nabla u\|_2$。除以非零范数并平方，再取 Dirichlet Rayleigh 下确界即得；用 $H_0^1(\Omega)$ 的定义也可由稠密性得到同一结论。每个紧含的测试开集体积至多 $\operatorname{vol}\Omega\le V/2$，也允许进入 $h(M)$ 的下确界，所以 $h_\Omega\ge h(M)$。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解。** 取较小体积的整个分支作为 $\Omega$，它开且闭、边界空，属于（17.1），故 $h(M)=0$。每个分支上分别取常数，并使两份常数按体积加权的和为零，可得到非零的全空间零均值函数。它的梯度为零，故平均零的 Rayleigh 下确界是零。第一正特征值则是两个分支正谱中的最小值，仍严格为正。失效的是“平均零已经剔除整个零本征空间”这一等同关系。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解。** 给 $g_+=(u-m)_+$、$g_-=(m-u)_+$ 的 $p$ 次方应用（17.1）和（17.2)，得到 $h\int g_\pm^p\le p\int g_\pm^{p-1}|\nabla g_\pm|$。在各自正的区域，$|\nabla g_\pm|=|\nabla u|$，这些区域互不相交。相加后由 Hölder，
$$
h\int |u-m|^p\le p\int |u-m|^{p-1}|\nabla u|
  \le p\|u-m\|_p^{p-1}\|\nabla u\|_p .
$$
若 $\|u-m\|_p=0$ 结论平凡，否则除掉共同因子即得。体积条件只依赖中位数，未使用 $\int u=0$。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**解。** 由 $A_K(t)=2\int_0^t e^{-2Ks}ds$，$A_K(t)/(2t)\to1$ 在 $t\downarrow0$ 成立。对小正 $s$ 将 $A_K(s)^{-1/2}$ 夹在任意接近 $(2s)^{-1/2}$ 的常数倍之间，积分得 $B_K(t)/\sqrt t\to\sqrt2$。当 $K>0$，$A_K(s)^{-1/2}\to\sqrt K$ 随 $s\to\infty$。先去掉任意固定的初始区间，再对剩余积分按上下界取平均，得 $B_K(t)/t\to\sqrt K$。短时的第一比值记录平方根扩散尺度；长时是这条曲率平滑估计所给的上界口径。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**解。** 令 $g=\mathbf1_\Omega-v/V$，把它展开到正特征值空间中。由于 $1-e^{-\lambda t}$ 在 $t>0$ 时关于 $\lambda$ 严格递增，$\langle g,(I-H_t)g\rangle\ge(1-e^{-\lambda_1t})\|g\|^2$ 取等当且仅当 $g$ 完全在 $\lambda_1$ 的特征空间里。该空间中的函数光滑；若这样的非零 $g$ 等于区域指标减均值，连续性会令它处处只取两个值（原等式几乎处处，且任意开球有正体积）。闭流形连通，连续函数不能只取两个不同值且两值都出现，矛盾。因此非平凡区域的第一条谱下界严格，后面用 $v\le V/2$ 的那次估计是另一条不等式。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**解。** $h=4/L$、Ricci 为零、$\lambda_1=4\pi^2/L^2$。Cheeger 下界为 $4/L^2$，相当于真实值的 $1/\pi^2$ 倍。令 $a_0=1-e^{-1}$，上界为 $32/(a_0^2 L^2)$，比真实值大一个 $8/(\pi^2 a_0^2)$ 的因子。两种估计都给 $L^{-2}$ 的缩放，系数不相等。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**解。** 对本征函数 $H_t f=e^{-\lambda t}f$，且 $\int|\nabla f|^2=\lambda\|f\|_2^2$，由无边界分部积分。式（18.1）的左侧积分为 $2t\lambda e^{-2\lambda t}\|f\|_2^2$，右侧由保积分为 $(1-e^{-2\lambda t})\|f\|_2^2$。除去非零因子 $e^{-2\lambda t}\|f\|_2^2$ 即得到所陈不等式。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**解。** 用空间周期平均的 Fourier 系数，对 $n\ne0$ 有 $\widehat f_n=(1-e^{-i\pi n})/(2\pi i n)$，故只在奇数 $n$ 非零，其模方为 $1/(\pi^2n^2)$。$v=L/2$、$V=L$，且 $\|f-v/V\|_2^2=L/4$。利用温差的谱恒等式并按正负频率配对，
$$
1-\Xi(t)=\frac{8}{\pi^2}\sum_{j=0}^\infty
       \frac{e^{-\lambda_1(2j+1)^2t}}{(2j+1)^2},
\qquad \lambda_1=(2\pi/L)^2 .
$$
将 $e^{-\lambda_1t}$ 提出，括号趋于 $8/\pi^2>0$，因为剩余部分的指数不大于 $e^{-8\lambda_1t}$，系数和有限。所以 $-t^{-1}\log(1-\Xi(t))\to\lambda_1$。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**解。** 模态 $e^{2\pi i kx/L}$ 在 $U_g f(x)=f(x-L/m)$ 下乘 $e^{-2\pi i k/m}$，故与特征标一致正好要求 $k\equiv-r\pmod m$。写 $k=mj-r$（$j\in\mathbb Z$），则通道谱按这样的波数列出：
$$
\left(\frac{2\pi}{L}\right)^2(mj-r)^2.
$$
相同非零平方只能来自波数 $k,-k$。既然 $k$ 在该剩余类，$-k$ 也在的充要条件是 $2r\equiv0\pmod m$。在这个条件下，每个非零值都有两个波数；否则每个值只由一个贡献。零波数只有在 $r=0$ 时存在，且只贡献一次。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**解。** 对径变换 $x\mapsto-x$ 无固定点；任一次数 $\ell$ 的齐次调和多项式在这变换下乘 $(-1)^\ell$。所以普通商 $\mathbb{RP}^2$ 只留下偶数级，$\ell=0$ 的常数属于它；第一个正级为 $\ell=2$，给值 $2\cdot3=6$，重数 $2\ell+1=5$。反变通道只留奇数级，没有常数；第一级 $\ell=1$ 给值 $2$、重数 $3$。两个通道将原来中各级振型完整分开，而不是将每级重数平均。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**解。** 偶函数的导数在 $0$ 为零，在 $L/2$ 也为零，因为反射固定该点模 $L$ 且反转局部坐标。奇函数在这两点的值为零。于是限制后的谱分别是长 $L/2$ 区间上的 Neumann 谱与 Dirichlet 谱：正值均为 $(2\pi k/L)^2$（$k\ge1$），重数一；Neumann 还多一个零值。所以两热迹之差为一。

独立看原圆的热迹，非零层由 $k,-k$ 两个模态组成，反射矩阵为 $\begin{pmatrix}0&1\\1&0\end{pmatrix}$，迹为零；常数层矩阵为 $(1)$。加热权后仍只有常数贡献一，因而 $T_g=1$。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**解。** 对任意可积函数 $h$，商测度满足 $\int_{M/G}h\,\mathrm d\operatorname{vol}_{M/G}=|G|^{-1}\int_M h\circ q\,\mathrm d\operatorname{vol}_M$。用此式积分（19.4），得
$$
\frac1{|G|}\sum_{g\in G}\int_M K(t;x,gy)\,\mathrm d\operatorname{vol}_M(y).
$$
每项以 $u=gy$ 换元，都等于 $\int_M K(t;x,u)\,\mathrm d\operatorname{vol}_M(u)=1$，因为原热半群保留常数。相加并只除一次 $|G|$ 后仍为一。若将（19.4）的右边额外除以 $|G|$，积分核将常数初值 $1$ 送成 $1/|G|$，除非群平凡才不出错。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**解。** 模态波数为 $(k_1,k_2)\in\mathbb Z^2$ 时，两平移的特征值分别为 $(-1)^{k_1}$、$(-1)^{k_2}$，故所求通道要求 $k_1$ 奇、$k_2$ 偶。相应 Laplace 值为 $(2\pi/L)^2(k_1^2+k_2^2)$。最小平方和为 $1$，只有 $(1,0),(-1,0)$ 两种，最低值重数二。再往上，若 $k_2=0$，下一可能是 $k_1^2=9$；若 $k_2\ne0$，其平方至少为 $4$，故次低平方和是 $5$，由 $(\pm1,\pm2)$ 独立选符号给四个波数，重数四。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解。** 前三个正级是 $\ell=1,2,3$，特征值依次为 $2,6,12$。对 $C_3$，只有当 $\ell=3$ 时方位波数中才首次出现 $k=\pm3$，此前只有 $k=0$，故三个重数为 $1,1,3$。对 $C_4$，三层都还没有 $k=\pm4$，三个重数皆为一。两商在列出的特征值位置相同，却可由第三个正值的重数区分。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解。** $C_4$ 的生成元转 $\pi/2$，本书所选方位权重 $k$ 上的作用为 $e^{ik\pi/2}$。它等于 $i$ 当且仅当 $k\equiv1\pmod4$。每级 $\ell$ 仅允许 $-\ell\le k\le\ell$，而各个允许权重恰有一维。因此在 $\ell=0$ 没有贡献；在 $\ell=1,2$ 只有 $k=1$；在 $\ell=3,4$ 则有 $k=-3,1$ 各一份。重数依次为 $0,1,1,2,2$，第一个特征值来自 $\ell=1$，为 $2$。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解。** $S$ 的坐标作用为 $(x_1,x_2,x_3)\mapsto(x_1,-x_2,-x_3)$，所以在多项式上交换 $w_+,w_-$ 并把 $z$ 变成 $-z$。先限制在 $C_m$ 的不变空间，再看半转：每对 $k,-k$（$k$ 是正的 $m$ 倍数）由 $S$ 互换，而 $S^2=1$，合起来恰有一个不变方向。权重零的单项式都是 $(w_+w_-)^a z^{\ell-2a}$，均乘 $(-1)^\ell$，故调和部分的零权重那一维也乘此号。合计得 $\lfloor\ell/m\rfloor+{\bf1}_{\{\ell\in2\mathbb Z\}}$。

因为 $S R_\alpha S=R_{-\alpha}$，所有群元分成 $m$ 个原轴旋转，与 $m$ 个 $R_{2\pi j/m}S$；后者既将第三轴反向，又在水平面作反射，因而是绕水平轴的半转，均有短时极限 $1/2$。非单位的原轴旋转迹的极限和在定理 20.3 中已算为 $(m^2-1)/6$。所以热迹减去 $Z_{S^2}(t)/(2m)$ 后的极限为
$$
\frac{(m^2-1)/6+m/2}{2m}
=\frac{m^2+3m-1}{12m}.
$$

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解。** 对半转，每个权重贡献 $(-1)^k$，而从 $-\ell$ 到 $\ell$ 的交替和等于 $(-1)^\ell$。因此
$$
T_{R_\pi}(t)=\sum_{\ell\ge0}(-1)^\ell e^{-t\ell(\ell+1)}.
$$
取（20.3）中的 $w=-1$，短时极限为 $1/(1+1)=1/2$。如果直接放弃热权，所得部分和依次为 $1,0,1,0,\ldots$，不收敛。极限是平滑加权后的极限，并不是无权级数的普通和值。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解。** 球的半径缩成 $1/\sqrt m$ 后，特征值乘 $m$，故其热迹是原球热迹在 $mt$ 的值。由第十章，它等于 $1/(mt)+1/3+O_m(t)$。商的热迹由（20.4）知道同样以 $1/(mt)$ 起首，但常数是 $(m^2+1)/(6m)$。商减同面积圆球面的常数差为
$$
\frac{m^2+1}{6m}-\frac13=\frac{(m-1)^2}{6m}>0\qquad(m\ge2).
$$
等谱必给完全相同的热迹，既然常数项不同，两者不等谱。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解。** 由（21.2）取关于 $m\in\mathbb Z$ 的最小值，得到
$$
\lambda_0=\frac{\operatorname{dist}(\theta,2\pi\mathbb Z)^2}{L^2}.
$$
最近的两个整数倍同时取最小值，恰当 $\theta$ 处于相邻整数倍的正中，即 $\theta\in\pi+2\pi\mathbb Z$；这时有两个独立的 Fourier 振型，重数二。其他情形最近点唯一，重数一。$\lambda_0=0$ 当且仅当 $\theta$ 是 $2\pi$ 的整数倍，也就是整个圆的绕行相位为一；这一条件不要求给出的 $\alpha$ 本身为零。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解。** 两坐标各自独立贡献 $(2\pi m_i-\theta_i)^2/L_i^2$，其中 $m_i\in\mathbb Z$。第一项在 $m_1=0,1$ 两个指标处同取 $\pi^2/L_1^2$，第二项只在 $m_2=0$ 取 $\pi^2/(4L_2^2)$。故最低值为二者之和，重数为二。改为 $\theta_2-2\pi$ 后，同一个新指标 $m_2$ 对应原指标 $m_2+1$，因为 $2\pi m_2-(\theta_2-2\pi)=2\pi(m_2+1)-\theta_2$。这是所有整数指标上的双射，保留每一个本征值及重数，而不只是最低本征值。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解。** 设 $\mu\cdot(1,0)=m$、$\mu\cdot(1/2,1)=n$。解得 $\mu=(m,n-m/2)$，对偶基为 $(1,-1/2),(0,1)$。谱值除以 $\pi^2$ 后是
$$
(2m-1)^2+(2n-m+1/2)^2.
$$
$m=0$ 或 $1$ 时第一项为 $1$，第二项均在 $n=0$ 取唯一最小值 $1/4$；其他 $m$ 的第一项已至少为 $9$。故最低值 $5\pi^2/4$，重数二。第二直角坐标的可选值带上了 $-m/2$，和第一坐标选择相耦合；分别把两个直角坐标四舍五入不一定得到一个可用的对偶格点。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解。** 记 $\bar f=L^{-1}\int_0^L f(s)\,ds$，并令 $\phi(x)=\int_0^x(f(s)-\bar f)\,ds$。被积函数是周期零平均，故 $\phi(x+L)=\phi(x)$，给全局光滑实相位。由于 $A=\bar f\,dx+d\phi$，式（21.1）说明乘 $e^{i\phi}$ 将常系数问题送到原问题；本征函数可取
$$
L^{-1/2}e^{i\phi(x)}e^{2\pi i m x/L},\qquad m\in\mathbb Z ,
$$
值为 $(2\pi m/L-\bar f)^2$。乘单位模相位是酉映射，所以这组函数仍归一且完备。异于均值的部分只改本征函数的局部相位，并不改频谱。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解。** 环面公式中的格为 $L\mathbb Z$，对正负 $m$ 合并，得
$$
H_0(t)-H_A(t)=\frac{2L}{\sqrt{4\pi t}}
\sum_{m\ge1}e^{-m^2L^2/(4t)}(1-\cos m\theta).
$$
第一项 $m=1$ 非零，所以首项是 $\frac{2L}{\sqrt{4\pi t}}(1-\cos\theta)e^{-L^2/(4t)}$。对 $m\ge2$，抽出 $e^{-L^2/t}$，余下指数不超过 $e^{-(m^2-4)L^2/4}$（$t\le1$），且 $|1-\cos m\theta|\le2$。余和一致有界，故余项 $O(t^{-1/2} e^{-L^2/t})$。即使某个较高绕行的相位恰为一，也不能抵消第一项的正贡献。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**解。** $A$ 在单位圆上的周期为 $2\pi\ne0$，而实恰当形式沿闭路积分为零，所以它不是实恰当形式。但 $g(x)=e^{2\pi i x}$ 全局单值，且 $-ig^{-1}dg=2\pi\,dx$，故它与零联络等价。$\Delta_A$ 的归一零基态为 $g$（圆周长度为一）；磁热算子是普通热算子经乘 $g$ 的酉共轭，所以 $K_A(t;x,y)=g(x)\overline{g(y)}K_0(t;x,y)$。在对角上两相位抵消，热核相同，积分后热迹完全相同。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**解。** 外微分和拉回交换，而 $d(x\,dy-y\,dx)=2dx\wedge dy$。在北极，两个坐标方向 $\partial_x,\partial_y$ 都是球面的切向量，限制后的二形式在这对向量上取 $2$，所以 $dA\ne0$。由零本征值判据，$\lambda_0(A)$ 不能为零；又它非负且达到最小值，故严格为正。单连通性可令闭一形式的实原函数在全局粘起来，却不会使一个并不闭的形式忽然变闭。局部曲率已经非零，不必检查较大的绕行周期。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**解。** 用归一常数 $\operatorname{Vol}(M)^{-1/2}$ 试验，得 $\lambda_0(A)\le \operatorname{Vol}(M)^{-1}\int_M|A|^2\,dV$。若 $d^*A=0$，积分分部给 $\int_M\langle A,d\phi\rangle\,dV=0$，所以
$$
\int_M|A+d\phi|^2\,dV=\int_M|A|^2\,dV+\int_M|d\phi|^2\,dV.
$$
因此在只用实光滑 $\phi$ 换规范时，该上界不能变小。圆值乘子却能给非实恰当的闭一形式。例如单位圆 $A=2\pi\,dx$ 是余闭的，而取 $g=e^{-2\pi i x}$ 有 $\eta_g=-2\pi\,dx$，故新联络 $A+\eta_g=0$，用常数即给精确上界零。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**解。** $u$ 不为零时，$\rho,g$ 都光滑，式（22.2）可直接积分。两个能量之差是连续非负函数 $\rho^2|\eta_g-A|^2$ 的积分；它为零当且仅当处处为零。由于 $\rho>0$，这正等价于 $\eta_g=A$。若 $u$ 是非常数的正实函数、$A=0$，则 $g=1$，条件成立，故能量比较取等。但此时 $d\rho=du$ 不恒为零，能量严格为正；零基态在普通闭连通流形上只能是常数。抗磁比较取等只去掉了相位额外贡献，不表示振幅没有变。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**解。** 普通热核非负、每个 $x$ 的总质量为一，故 $|e^{-t\Delta}f|^p\le e^{-t\Delta}|f|^p$（$p$ 有限）由 Jensen 得到。对 $x$ 积分，用热核对称性使另一个变量积分同样为一，故普通算子不放大 $L^p$ 范数。$p=\infty$ 时直接用总质量一即可。结合模长比较得结论；一般 $L^p$ 输入也可直接用热核模长界。对 $t\ge1$，
$$
H_A(t)=\sum_j e^{-(t-1)\lambda_j(A)}e^{-\lambda_j(A)}
\le e^{-(t-1)\lambda_0(A)} H_A(1).
$$
若 $\lambda_0(A)>0$，右端趋零。普通热迹总含常数模给的一项 $1$，所以取 $t$ 足够大时，磁热迹严格更小。

</div>
