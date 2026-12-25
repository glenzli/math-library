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

<div data-mb-solution="ch14-ex06-answer" data-mb-for="ch14-ex06">

**解 14.6。** 在 $x$ 处将常向量 $b$ 投影到切空间，得 $\nabla f_b=b-r_0^{-2}f_b(x)x$。沿任一切向量 $X$ 进行环境求导，得到 $-r_0^{-2}\bigl(X(f_b)x+f_b X\bigr)$。第一项沿法线，投影到切空间后只保留 $-r_0^{-2}f_b X$，所以 $\nabla^2 f_b=-r_0^{-2}f_b g$，取迹即 $-\Delta f_b=d r_0^{-2}f_b$。球面 Ricci 曲率为 $(d-1)r_0^{-2}g$，由定理 14.6 得第一正特征值就是 $d r_0^{-2}$。在这一特征值处，每个本征函数都满足 (14.8)。在固定点 $p$ 的值和梯度决定它在所有从 $p$ 出发的测地线上的值，因为沿线满足同一个二阶常微分方程。由最短段存在，这些值确定全函数，所以该本征空间维数至多 $d+1$。$b\mapsto f_b$ 线性单射，给出全部 $d+1$ 个独立方向。

</div>

<div data-mb-solution="ch14-ex07-answer" data-mb-for="ch14-ex07">

**解 14.7。** 商映射局部等距，商函数拉回恰是球面上在 $x\mapsto-x$ 下不变的函数，且拉回与 Laplace 交换。球谐分解中，次数 $\ell$ 对应特征值 $\ell(\ell+d-1)/r_0^2$，特征函数来自齐次调和多项式，故其对跖奇偶性为 $(-1)^\ell$。去掉常数后，第一个允许的次数是 $2$。例如 $x_1^2-x_2^2$ 是二次调和多项式，确给商上的非零本征函数。故 $\lambda_1(\mathbb{RP}^d)=2(d+1)/r_0^2$。商的 Ricci 与圆球同为 $(d-1)r_0^{-2}g$，定理只要求下界 $d/r_0^2$，这里严格超过这一值。

</div>

<div data-mb-solution="ch14-ex08-answer" data-mb-for="ch14-ex08">

**解 14.8。** 写 $u=f-\bar f=\sum_{j\ge1}c_j e_j$，正交本征基中各 $\lambda_j\ge d\kappa$。分部积分和 Parseval 恒等式给

$$
\|u\|_2^2=\sum_{j\ge1}|c_j|^2\le\frac1{d\kappa}\sum_{j\ge1}\lambda_j|c_j|^2
=\frac1{d\kappa}\int_M|\nabla f|^2\,\mathrm dV_g.
$$

热半群给出 $\|H_tf-\bar f\|_2^2=\sum_j e^{-2t\lambda_j}|c_j|^2\le e^{-2td\kappa}\|u\|_2^2$，取平方根得到所求的衰减率。对 $u\ne0$ 且 $t>0$，两个估计各自取等都要求所有非零系数只出现在 $\lambda_j=d\kappa$ 处。由定理 14.6 与练习 14.6，这恰在 $M$ 是指定半径的圆球、且 $u$ 是非零线性坐标限制时发生。

</div>

<div data-mb-solution="ch14-ex09-answer" data-mb-for="ch14-ex09">

**解 14.9。** 乘积 Ricci 在两个切向直和分量上分别是 $A=(a-1)/r_1^2$ 和 $B=(b-1)/r_2^2$ 倍的度量，故 $d=a+b$ 时最大的 $\kappa$ 为 $\min(A,B)/(d-1)$。两球各取一套完整正交本征基，其基函数乘积由 Fubini 给出乘积的完整正交基，Laplace 对它作用时本征值相加。两组谱都有零常数项，故第一正值是

$$
\lambda_1=\min\!\left\{\frac{a}{r_1^2},\frac{b}{r_2^2}\right\}
=\min\!\left\{\frac{a}{a-1}A,\frac{b}{b-1}B\right\}.
$$

因 $2\le a,b<d$，两个系数 $a/(a-1)$ 和 $b/(b-1)$ 都严格大于 $d/(d-1)$，而 $A,B>0$。所以两项都严格超过 $d\min(A,B)/(d-1)=d\kappa$，其最小值也严格超过。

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


## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**解。** 第一横向激发为 $\epsilon^{-2}(\pi/a)^2=16\pi^2$。横向基模的谱为 $(m\pi/2)^2$，从 $m=0$ 开始；低于阈值正是 $m=0,\ldots,7$ 八个值。恰在阈值时，既有横向基模与 $m=8$ 的组合，也有横向第一激发与 $m=0$ 的组合。没有更高横向支能够进入这个能量，所以重数恰为二。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**解。** 长向常数模能量为零；横向最低模由 $n=1$ 给能量 $\pi^2/\epsilon^2$，它就是原算子的最低能量。减去后，第一支纯横向激发由 $n=2$ 给出，能隙为 $(4\pi^2-\pi^2)/\epsilon^2=3\pi^2/\epsilon^2$。因此式（23.2）给
$$
\big\|(A_\epsilon+I)^{-1}-J(H_\parallel+I)^{-1}J^*\big\|
\le \frac{1}{1+3\pi^2/\epsilon^2}.
$$
本例长向有零模，故这也是正交补上实际最大预解算子特征值；原能量最低并不是横向常数函数。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**解。** 在横向基模子空间，两份热算子相同；在正交补上，比较算子为零，而全算子的热特征值不超过 $e^{-tg/\epsilon^2}$。故差的算子范数至多这个量。算子范数只读最大的剩余热特征值；热迹差则把所有剩余模式相加，在乘积情形恰等于
$$
Z_\parallel(t)\big(\widehat Z_\perp(t/\epsilon^2)-1\big).
$$
于是它还带有长方向的热迹，以及横向高阶指数的求和，不能拿单个最大特征值直接代替总迹。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**解。** 横向 Neumann 的基模 $n=0$，第一激发差为 $\pi^2$，故 $\widehat Z_\perp(\sigma)-1\sim e^{-\pi^2\sigma}$。横向 Dirichlet 的基模 $n=1$，第一激发差为 $3\pi^2$，故对应差为 $e^{-3\pi^2\sigma}$ 的首项。两种横向基模各自都只有一个，减去基能后这支都贡献相同的常数 $1$。所以大 $\sigma$ 时（23.4）都以 $L/\sqrt{4\pi\sigma}$ 为主项，只是趋向主项的指数速度不同。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**解。** 取 $\epsilon$ 足够小使 $\epsilon^{-2}g>E$，谱窗口内只有横向基模。长方向的序号满足 $m\le L\sqrt E/\pi$，所以 Neumann 时计数为 $1+\lfloor L\sqrt E/\pi\rfloor$（包含零模），Dirichlet 时为 $\lfloor L\sqrt E/\pi\rfloor$。等号允许进入同一窗口，这正是取下整的原因。若横向取 Dirichlet 而未减去基能，原谱的下界为 $\pi^2/(\epsilon^2 a^2)$，终将超过固定 $E$，故此时原窗口的计数为零。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**解。** 物理条带上的函数为 $U(x,y)=v(x)/\sqrt\epsilon$。故
$$
\int_{\Omega_\epsilon}|U|^2=\int_0^L\frac{|v(x)|^2}{\epsilon}\epsilon h(x)\,dx=\int_0^L h(x)|v(x)|^2\,dx.
$$
因为 $U_y=0$、$U_x=v'/\sqrt\epsilon$，能量同理为 $\int_0^L h(x)|v'(x)|^2\,dx$。若丢掉 $h$，则在相同幅度或相同导数下，宽和窄的截面被算成同样的质量或同样的能量；这改变了 Rayleigh 比值，因而不能简单用普通区间 Laplace 谱代替。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**解。** 对非零 $v$，分子与分母分别用 $h_{\min},h_{\max}$ 上下夹住，得
$$
\frac{h_{\min}}{h_{\max}}
\frac{\int|v'|^2}{\int|v|^2}
\le\frac{\int h|v'|^2}{\int h|v|^2}
\le
\frac{h_{\max}}{h_{\min}}
\frac{\int|v'|^2}{\int|v|^2}.
$$
两端使用同一个形式域 $H^1(0,L)$。对每个固定的 $k+1$ 维子空间取上确界，再对这些子空间取下确界，就分别得到两个有效谱界。不必假定两种算子的特征函数在两个内积下都是同一组正交基。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**解。** 令 $\alpha=c/2\ne0$。对 $w$ 解 $-w''+\alpha^2w=\nu w$，在两端都要求 $w'=\alpha w$。若 $\nu>\alpha^2$，设 $k=\sqrt{\nu-\alpha^2}$，则 $w=A\cos(kx)+B\sin(kx)$，左端给 $kB=\alpha A$。代入右端得 $-A(k+\alpha^2/k)\sin(kL)=0$，故非零解需要 $k=n\pi/L,\ n\ge1$。若 $\nu=\alpha^2$，则 $w=A+Bx$，两端给 $B=\alpha A=\alpha(A+BL)$，推出 $B=0$、$A=0$。若 $0\le\nu<\alpha^2$，设 $\rho=\sqrt{\alpha^2-\nu}>0$；解为 $A\cosh(\rho x)+B\sinh(\rho x)$，左端给 $\rho B=\alpha A$，右端给
$$
A(\rho-\alpha^2/\rho)\sinh(\rho L)=0 .
$$
非零解必须 $\rho=|\alpha|$，即 $\nu=0$，此时 $w$ 是 $e^{\alpha x}$ 的倍数。因此全谱为 $0$ 和 $\alpha^2+(n\pi/L)^2,\ n\ge1$；原本的零模仍保留，不是被常势抬高。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**解。** 归一化意味着 $\|u\|_h=1$，特征函数能量为 $q_\epsilon(u)=\lambda_{k,\epsilon}$。用（24.2）的第一式与上界 $\lambda_{k,\epsilon}\le\nu_k$，得
$$
\|u-v\|_h^2\le\frac{\epsilon^2 h_{\max}^2}{\pi^2}\lambda_{k,\epsilon}
\le\frac{\epsilon^2 h_{\max}^2}{\pi^2}\nu_k .
$$
取平方根得结果。$k=0$ 时 $\nu_0=0$，故 $u=v$ 几乎处处，确实没有横向变化；而 $q_\epsilon(u)=0$ 还使 $v'$ 为零，所以它是整个连通条带上的常数模。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**解。** 乘上 $b$ 后，算子表达式变成 $-(bh)^{-1}(bhv')'=-h^{-1}(hv')'$；范数和能量都乘 $b$，故边界条件、Rayleigh 比值、有效谱都不变。新的 $h_{\max}$ 和 $\|h'\|_\infty$ 各乘 $b$，所以（24.3）中的两处 $\epsilon^2$ 误差项整体乘 $b^2$。而物理区域 $\{0<y<\epsilon bh(x)\}$ 正是旧形状将 $\epsilon$ 换成 $b\epsilon$，它应产生完全相同的误差重标。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**解 25.1。** 在 $d$ 维，$a_t=(1+t)^{d-2}a_0$、$b_t=(1+t)^d b_0$，故
$$
 a_1=(d-2)a_0,\quad a_2=\frac{(d-2)(d-3)}2a_0,\quad
 b_1=db_0,\quad b_2=\frac{d(d-1)}2b_0 .
$$
因为 $a_0(u,u_j)=\lambda b_0(u,u_j)$ 且 $u$ 与 $u_j$ 正交，所有 $j\ne k$ 的 $Q_1$ 矩阵元都为零。一阶系数为 $-2\lambda$，$Q_2(u,u)=(-2d+3)\lambda$，用 (25.2) 得 $c=(-2d+3)\lambda+2d\lambda=3\lambda$。它与 $(1+t)^{-2}\lambda$ 的系数相同，因此 $\lambda''(0)=6\lambda$。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**解 25.2。** 对 $b_t(u(t),u(t))=1$ 微分，有 $2b_0(w,u)+b_1(u,u)=0$，所以 $w$ 比固定投影规范的解多 $-\tfrac12b_1(u,u)u$。不先置 $b_0(w,u)=0$ 地展开二阶方程，得到
$$
 c=Q_2(u,u)-\ell b_1(u,u)+Q_1(w,u)-\ell b_0(w,u).
$$
对 $w$ 所加的任意倍数 $\alpha u$，最后两项改变量为 $\alpha[Q_1(u,u)-\ell b_0(u,u)]=0$。振型导数的规范不同，特征值曲率相同。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**解 25.3。** 直线近似的加速度为零，真实旋转的加速度为 $W=J^2x=-x$。于是在固定域展开里，真实旋转减直线近似的 $\lambda''(0)$，等于速度 $-x$ 的一阶导数。速度 $-x$ 使区域整体以 $1-t$ 缩放，$\lambda'(0)=+2\lambda$。真实旋转保持原谱，二阶导数为零，推出直线近似的二阶导数为 $-2\lambda$。差异来自路径二阶，而不是两者的一阶约化预解不同。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**解 25.4。** 此处 $a_2=b_1=b_2=0$。基态 $u$ 对应 $\lambda_1$，所有其余分母为正，且
$$
 \lambda_1''(0)=-2\sum_{j\ge2}
             \frac{|\langle Wu,u_j\rangle_{L^2}|^2}{\lambda_j-\lambda_1}\le0.
$$
等号成立恰在 $Wu$ 与所有其他模态正交，即 $Wu$ 等于某个常数乘 $u$。连通域上基态的正代表在内部严格正，因此 $W$ 必几乎处处等于该常数。反过来常数势只是把整张谱线性平移，二阶项确为零。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**解 25.5。** 目标 $2$ 的一阶系数为 $M_{22}=0$。旧模态 $1,4$ 分别给分母 $-1,2$，而直接二阶项为零，所以
$$
 c=-\frac{a^2}{1-2}-\frac{b^2}{4-2}=a^2-\frac{b^2}{2}.
$$
例如 $(a,b)=(1,0)$ 时 $c=1$，$(0,1)$ 时 $c=-1/2$，$(1,\sqrt2)$ 时为零。最后一组不是两个耦合分别消失，而是不同号的分母造成抵消。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**解 26.1。** 记 $B=\pi^2/L^2$。分离变量后，指标 $(p,q)$ 的本征值为 $B[p^2/(1+\gamma t+at^2)^2+q^2/(1+\gamma t+bt^2)^2]$。用
$$
 (1+\gamma t+ct^2)^{-2}
    =1-2\gamma t+(3\gamma^2-2c)t^2+O(|t|^3)
$$
得簇的共同一阶系数为 $-10\gamma B$，二阶系数为 $B(15\gamma^2-8a-2b)$ 和 $B(15\gamma^2-2a-8b)$。当且仅当 $a\ne b$ 有二阶分裂，且间隙的领先项为 $6B|a-b|t^2$。这是直接可分离模型，不需要对有角边界套用光滑的形状积分。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**解 26.2。** 两个基向量的一步邻居分别为 $\{n-1,n+1\}$ 与 $\{-n-1,-n+1\}$。当 $n\ge2$，这两组互不相交，所以不存在两步之间的公共中间态，二阶的非对角项为零。对角分母由平方差得 $1-2n$、$1+2n$，故
$$
 S=\left(\frac1{2n-1}-\frac1{2n+1}\right)I_2
   =\frac{2}{4n^2-1}I_2 .
$$
理论给两条谱之差为 $O(|t|^3)$，没有二阶分裂；仅从本次二阶计算不能断定三阶或更高阶一定也不分裂，更不能断定对非零 $t$ 的谱仍重合。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**解 26.3。** 向上加一的 Fourier 步长带相位 $e^{-i\phi}$，向下减一带 $e^{i\phi}$。回到自己走的是相反两步，乘积为一。由 $e_{-1}$ 经 $e_0$ 到 $e_1$ 则走两次向上，乘积为 $e^{-2i\phi}$，故
$$
 S(\phi)=\begin{pmatrix}2/3&e^{-2i\phi}\\ e^{2i\phi}&2/3\end{pmatrix}.
$$
对角相位矩阵 $\operatorname{diag}(e^{-i\phi},e^{i\phi})$ 将 $\phi=0$ 的矩阵共轭为此矩阵，故二阶系数不变。高的一支由 $\cos(x-\phi)$ 引出，低的一支由 $\sin(x-\phi)$ 引出；这也是整个圆周平移共轭的结果。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**解 26.4。** 一阶型为 $Q_1=(\mu-\lambda\rho)b_0+Q$，故共同一阶系数为 $\widehat\mu=\mu-\lambda\rho$。在簇外模式的分子中，$b_0$ 的交叉项为零，因而约化预解只看 $Q$。又 $Q_2=A_2$，所以
$$
 \widehat S_{ij}=A_2(u_i,u_j)-\rho\widehat\mu\,\delta_{ij}
       -\sum_{\lambda_r\ne\lambda}
                   \frac{Q(u_i,v_r)Q(u_j,v_r)}{\lambda_r-\lambda}.
$$
在固定 $A_2,Q$ 的情况下，$-\rho\widehat\mu I$ 给每个二阶系数加同一数，不改变它们的间距。也能直接把方程除以 $1+\rho t$ 检查这个标量项；约化耦合仍来自簇外。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**解 26.5。** 四维压缩中，$e_1,e_{-1}$ 只能分别通过 $e_2,e_{-2}$ 回到自己，所以 $S=-I_2/3$，两条二阶系数都是 $-1/3$。五维压缩把 $e_0$ 也加入，恢复二阶矩阵的所有单位耦合项，故系数为 $-1/3,5/3$。二阶需要的所有簇外中间态都必须一步可达；从目标簇一步可达的只有 $e_{-2},e_0,e_2$，全在后一压缩里。更远模式并未被证明对高阶也完全无关。

</div>

## 第二十七章　Robin 边界罚项与 Dirichlet 极限

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

以归一化常值 $|\Omega|^{-1/2}$ 作试探，得到 $\lambda_1(\beta)\le \beta|\partial\Omega|/|\Omega|$。对归一基态 $u_\beta$，梯度平方范数不超过这个上界，故趋于零。由连通有界区域的 Poincaré 不等式，$u_\beta$ 与自身均值的 $H^1$ 差趋于零。可把均值选为实非负（乘一个常相位），归一化便使均值趋于 $|\Omega|^{-1/2}$。迹连续性所以给 $\|\gamma u_\beta\|^2\to|\partial\Omega|/|\Omega|$。而 $\lambda_1(\beta)/\beta\ge\|\gamma u_\beta\|^2$；与试探上界夹逼即得。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

小 $\beta$ 时 $k\to0$，$k\tan(ka)=a k^2+O(k^4)$，因而 $\lambda_1(\beta)=k^2=\beta/a+O(\beta^2)$。大 $\beta$ 时令 $\delta=\pi/2-ka$，方程给 $\beta a=(\pi/2-\delta)\cot\delta=\pi/(2\delta)-1+O(\delta)$，故 $\delta=\pi/(2a\beta)+O(\beta^{-2})$。代入平方得
$$
\lambda_1(\beta)=\frac{\pi^2}{4a^2}-\frac{\pi^2}{2a^3\beta}+O(\beta^{-2}).
$$
这与从 Dirichlet 值下方逼近相符；若用区间总长 $2a$ 表示，小参数首项是 $2\beta/(2a)$。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

将原区域试探函数 $u$ 变成 $u_s(x)=u(x/s)$。平方质量乘 $s^d$，梯度能量乘 $s^{d-2}$，边界平方质量乘 $s^{d-1}$，故其在新区域、参数 $\beta$ 下的 Rayleigh 商，正是旧区域、参数 $s\beta$ 的商乘 $s^{-2}$。这样的变量变换给两边所有试验子空间的一一对应，由极小极大得 $\lambda_k^{\,s\Omega}(\beta)=s^{-2}\lambda_k^\Omega(s\beta)$。因此保持几何相似后的无量纲边界强度需要保持长度乘 $\beta$ 不变。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

在 $E_k$ 用 $L^2$ 正交归一的本征基展开 $u=\sum_{i\le k}c_i u_i$。弱本征方程让形式矩阵对角，故
$$
\beta\|\gamma u\|^2\le q_\beta[u]=\sum_{i\le k}\lambda_i(\beta)|c_i|^2
\le \lambda_k^D\sum_{i\le k}|c_i|^2
=\lambda_k^D\|u\|^2.
$$
开平方即得，且这个界不依赖在重特征空间里选哪一个正交基。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

右端 Neumann 由 $u(x)=\cos(k(L-x))$ 自动满足。左端外法向是负坐标方向，因此 $-k\sin(kL)+\beta\cos(kL)=0$，即 $k\tan(kL)=\beta$。正罚项消去零模态；从 $0<kL<\pi/2$ 内的严格单调性得到最小正根。它随 $\beta\to\infty$ 趋于 $\pi/(2L)$，所以能量趋于 $\pi^2/(4L^2)$。若两端都变 Dirichlet，第一能量是 $\pi^2/L^2$，相差四倍，因为一面仍能保留非零的边界值。

</div>

## 第二十八章　吸引型 Robin 边界层与区间的双峰分裂

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

对 $u\in H^1(0,\infty)$，$|u|^2$ 的导数可积，且 $|u|^2$ 本身可积，所以无穷远的极限存在且为零。展开平方并积分得
$$
\int_0^\infty |u'+\alpha u|^2
=\int_0^\infty|u'|^2-\alpha|u(0)|^2+\alpha^2\int_0^\infty|u|^2.
$$
平方项非负，取 $u'+\alpha u=0$ 即达下界；归一的正解为 $u(x)=\sqrt{2\alpha}\,e^{-\alpha x}$。并且 $-u'(0)=\alpha u(0)$，符合左端外法向与吸引符号。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

偶负模态在三个情形都存在；奇负模态只在 $\alpha a=2$ 存在，故负特征值数依次为一、一、二。临界 $\alpha a=1$ 时，解零能量方程得 $u(x)=c+dx$。将两端条件写成 $d=\alpha(c+da)$、$-d=\alpha(c-da)$，相加得 $c=0$，而 $d$ 可取任意常数。所以 $u(x)=x$ 给零模态，零特征值单重。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

负能量写成 $-\kappa^2$ 后，满足右端 Dirichlet 的非零解与 $\sinh(\kappa(L-x))$ 成比例。左端条件 $-u'(0)=\alpha u(0)$ 化成 $\kappa\coth(\kappa L)=\alpha$；左端严格递增且极限从 $1/L$ 到无穷，故恰在 $\alpha>1/L$ 时有一个负根。它满足 $\alpha-\kappa=(\alpha+\kappa)e^{-2L\kappa}$。先用 $\kappa\ge\alpha-1/L$ 得 $\alpha-\kappa=O(\alpha e^{-2L\alpha})$，代回指数再展开，得到 $\kappa=\alpha-2\alpha e^{-2L\alpha}+O(\alpha^2 e^{-4L\alpha})$。因此能量为 $-\alpha^2+4\alpha^2 e^{-2L\alpha}+O(\alpha^3 e^{-4L\alpha})$，从上方趋近半直线的主项。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

固定除第 $j$ 个坐标以外的各坐标，将梯度的第 $j$ 项和该坐标的两张端面迹合在一起，正是一个区间 Robin 形式。沿其余坐标积分，就有下界 $\lambda_1^{(0,L_j)}(-\alpha)\|u\|^2$。对各 $j$ 相加即得总下界。反过来，取各个归一区间基态的乘积，算出的各项能量恰好分别达到这几个下界，所以最低能量是它们之和。每项由（28.2）是 $-\alpha^2+o(\alpha^2)$，总前导量是 $-d\alpha^2$，并非光滑域的 $-\alpha^2$（在 $d>1$ 时）。角点处能同时沿多个方向局域，这与逐方向的计算一致。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

未归一化的函数可写成 $w_\pm(x)=e^{-\kappa(a-x)}\pm e^{-\kappa(a+x)}$。两个平方项积分之和是 $(1-e^{-4a\kappa})/\kappa$，交叉项是 $\pm4a e^{-2a\kappa}$，所以 $\|w_\pm\|_2^2\sim1/\kappa$。在题给区间中，两个到端点的距离至少均为 $\delta$；用 $|z_1\pm z_2|^2\le2(|z_1|^2+|z_2|^2)$ 后分别积分，质量上界是 $2e^{-2\kappa\delta}/\kappa$。除以归一化所用的平方范数，就得到 $O(e^{-2\kappa\delta})$，对两种奇偶性都成立。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**29.1 解。** 令 $k=\sqrt\mu$。当 $k\to0$ 时，$\sinh(ks)=ks+O(k^3)$ 对固定有限 $s$ 成立，故
$$
 G_{L,\mu}(x,y)\longrightarrow
 \frac{x_<(L-x_>)}L .
$$
零质量核的对角线为 $x(L-x)/L$。由 (29.4) 的迹与对角线积分关系，
$$
 T_L(0)=\frac1L\int_0^L (Lx-x^2)dx
       =\frac1L\left(\frac{L^3}2-\frac{L^3}3\right)
       =\frac{L^2}6 .
$$
这一结果发生在两端 Dirichlet 情形，因首本征值严格为正，零质量预解有定义。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**29.2 解。** 对 $L=\pi$，谱值为 $\lambda_n=n^2$。在 $\mu=1$ 时 $k=1$，定理29.2 给
$$
 \sum_{n\ge1}\frac1{n^2+1}
 =\frac{\pi\coth\pi-1}{2}.
$$
定理29.3 的归一化谱乘积则给
$$
 \prod_{n\ge1}\left(1+\frac1{n^2}\right)
       =\frac{\sinh\pi}{\pi}.
$$
二者一个是所有预解本征值的和，另一个是加质量前后各谱值的比的乘积，联系在于前者是后者对质量取对数后的导数，而非后者本身的导数。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**29.3 解。** 利用精确式及 $\sinh(kL)=e^{kL}(1-e^{-2kL})/2$，
$$
 \log\Delta_L(\mu)
 =kL-\log(2kL)+\log(1-e^{-2kL})
 =kL-\log(2kL)+o(1).
$$
换回 $k=\sqrt\mu$ 得所求式。另一方面 $\coth(kL)=1+O(e^{-2kL})$，由 (29.5)
$$
 T_L(\mu)=\frac L{2k}-\frac1{2k^2}+O(e^{-2kL}/k),
$$
故首项为 $L/(2\sqrt\mu)$。这里直接使用精确迹公式，而不是对上一个 $o(1)$ 项不加条件地微分。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**29.4 解。** 对每个 $n$，长度由 $L$ 改为 $bL$ 后，谱值满足 $\lambda_n(bL)=b^{-2}\lambda_n(L)$。故逐项有
$$
 1+\frac{\mu}{\lambda_n(bL)}
   =1+\frac{b^2\mu}{\lambda_n(L)},
 \qquad
 \frac1{\lambda_n(bL)+\mu}
   =\frac{b^2}{\lambda_n(L)+b^2\mu}.
$$
第一式取收敛无穷积给 $\Delta_{bL}(\mu)=\Delta_L(b^2\mu)$；第二式求收敛级数给 $T_{bL}(\mu)=b^2T_L(b^2\mu)$。若用双曲函数闭式核对，同样是无量纲参数 $\sqrt\mu\,L$ 被保留并按长度缩放。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**29.5 解。** Neumann 正谱与 Dirichlet 正谱相同，但零模要另乘质量比。从 (29.10) 得
$$
 \frac41\frac{\sinh2/2}{\sinh1}
    =\frac{2\sinh2}{\sinh1}=4\cosh1 .
$$
取对数后对 $\mu$ 微分，固定参考质量 $\nu$，结果为 Neumann 全预解迹 (29.9)。代入 $\mu=4$、$k=2$、$L=1$ 得
$$
 \frac14\coth2+\frac18 .
$$
若错误地删去零模，前一乘积会少四倍，后一迹会少 $1/4$。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**30.1 解。** 当两边长度均为 $a$ 时，$d_\mu=2k\coth(ka)$，$d_0=2/a$。因此由 (30.5)
$$
       \frac{\Delta_{2a}(\mu)}{\Delta_a(\mu)^2}
        =ka\coth(ka).
$$
独立地代入上一章的 $\Delta_L$，得
$$
 \frac{\sinh(2ka)/(2ka)}{[\sinh(ka)/(ka)]^2}
 =\frac{ka\,2\sinh(ka)\cosh(ka)}{2\sinh^2(ka)}
 =ka\coth(ka).
$$
两种路径完全一致，且 $k\downarrow0$ 时结果趋一，符合归一化。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**30.2 解。** 两段的齐次线性函数为 $w_0(x)=x$ 在 $0\le x\le1$ 时，而 $w_0(x)=2-x$ 在 $1\le x\le2$ 时。因而
$$
 \|w_0\|_{L^2}^2=\int_0^1x^2dx+\int_1^2(2-x)^2dx=\frac23.
$$
又 $d_0=1+1=2$，由 (30.3)，迹差为 $(2/3)/2=1/3$。用定理29.2 的零质量迹公式独立计算，
$$
        T_2(0)-2T_1(0)=\frac{2^2}6-\frac26=\frac13.
$$
这说明整个无限维迹差在此次切口中恰由一个界面函数贡献。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**30.3 解。** 三段长度均为一，所以
$$
 M_0=\begin{pmatrix}2&-1\\-1&2\end{pmatrix},
 \qquad\det M_0=3 .
$$
取 $W_0$ 的两列为两个线性帽函数：每列在所属内部节点为一、其他节点为零，支撑在与所属节点相邻的两段。每列平方积分为 $2/3$，相邻帽函数只在中间一段同时非零，内积为 $\int_0^1x(1-x)dx=1/6$。由证明中 $M_\mu'=W_\mu^*W_\mu$ 及 $w_\mu$ 向线性函数的连续极限，得到
$$
 M'_0=\begin{pmatrix}2/3&1/6\\1/6&2/3\end{pmatrix}
$$
作为右极限。因 $M_0^{-1}=\frac13\begin{pmatrix}2&1\\1&2\end{pmatrix}$，
$$
 \operatorname{tr}(M_0^{-1}M'_0)
 =2\left(\frac23\cdot\frac23+\frac13\cdot\frac16\right)=1.
$$
原区间与三小段的零质量迹差直接为 $3^2/6-3/6=1$，与界面矩阵的迹完全一致。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**30.4 解。** 由 (30.6)，
$$
 M_\mu=k\begin{pmatrix}
 2\coth k&-1/\sinh k\\
 -1/\sinh k&2\coth k
 \end{pmatrix}.
$$
故 $\det M_\mu=k^2(4\coth^2 k-\sinh^{-2}k)=k^2(4+3/\sinh^2 k)$，其中用了 $\coth^2 k=1+\sinh^{-2}k$。从 (30.7) 及 $\det M_0=3$ 得
$$
 \frac{\Delta_3(\mu)}{\Delta_1(\mu)^3}
  =\frac{k^2}3\left(4+\frac3{\sinh^2 k}\right).
$$
独立地用三倍角公式 $\sinh(3k)=3\sinh k+4\sinh^3 k$，
$$
 \frac{\sinh(3k)/(3k)}{[\sinh k/k]^3}
 =\frac{k^2}3\,\frac{\sinh(3k)}{\sinh^3 k}
 =\frac{k^2}3\left(\frac3{\sinh^2 k}+4\right),
$$
得到同一结果。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**30.5 解。** 每段长度 $\ell_j$ 为固定正数，因此当 $k\to\infty$ 时，$\coth(k\ell_j)\to1$ 而 $1/\sinh(k\ell_j)\to0$。于是由 (30.6)，
$$
 \frac{(M_\mu)_{ii}}{2k}\to1,\qquad
 \frac{(M_\mu)_{i,i+1}}{2k}\to0.
$$
其他非对角元恒零，固定有限维数内得到 $M_\mu/(2k)\to I_m$。行列式连续，于是 $\det M_\mu/(2k)^m\to1$。由拼接公式，
$$
 \frac{\Delta_L(\mu)}{\prod_j\Delta_{\ell_j}(\mu)}
    \sim\frac{(2k)^m}{\det M_0}
    =\frac{(2\sqrt\mu)^m}{\det M_0}.
$$
这个主项要求切口数目和各个正长度固定；如果某段长度同时趋零，双曲函数的极限就未必统一成立。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**解 31.1。** 用同一个坐标顺次经过整条路径。每个内顶点处，若左端区间在此结束，则左侧向边内导数为全局左导数的负值，右侧则为全局右导数。Kirchhoff 条件恰为左右导数相同，连续条件给函数值相同，两侧连成一个 $H^2$ 函数；路径两端的度一条件为 Neumann。因此波数为 $j\pi/(n\ell)$、$j=0,1,\ldots$，每个为单重。编号顶点 $h=0,\ldots,n$，取 $x_h=\cos(j\pi h/n)$。内点平均由和角公式给 $\cos(j\pi/n)x_h$；在端点 $h=0,n$，同一等式利用 $\sin(j\pi)=0$ 也成立。$0\le j\le n$ 给 $n+1$ 个不同的矩阵特征值，已是全部。路径为树且为二部图，整数半波由 (31.3) 给重数 $(n)-(n+1)+2=1$。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**解 31.2。** 若中心值为 $c$、叶值为 $x_1,\dots,x_d$，平均算子把中心送到 $d^{-1}\sum_j x_j$，把每片叶送到 $c$。因此 $+1$ 和 $-1$ 各为单重，分别由同值与中心、叶相反的值给出。中心为零且叶值的和为零的空间给特征值零，重数 $d-1$。所以非例外波数恰为 $k=(j+1/2)\pi/\ell$（$j\ge0$），重数 $d-1$；整数半波 $k=j\pi/\ell$（$j\ge1$）在二部树上各为单重。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**解 31.3。** 三角形的邻接矩阵为 $J_3-I_3$，除以度数二以后，谱为 $1,-1/2,-1/2$。因此普通波数满足 $\cos(k\ell)=-1/2$，即为 $2\pi n/(3\ell)$，其中 $n$ 为不被三整除的正整数，各重二。此图非二部，且 $|E|=|V|=3$；偶数半波有重数二，恰对应 $n$ 是三的正倍数，奇数半波的重数为零。合并后，所有正波数都是 $2\pi n/(3\ell)$、各重二，零单重，符合圆上的正弦和余弦模式。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**解 31.4。** 图有五个顶点、六条边，且两个奇循环都使交替顶点条件不可能非零，故奇数半波的重数为 $6-5=1$。把两个三角形分别从公共顶点出发循环定向，按走过的三条边分别赋值 $(1,-1,1)$ 与 $(-1,1,-1)$ 给系数 $b_e$。由于 $\epsilon=-1$，每条边在两端的系数同号。非公共顶点相邻两项互消，公共顶点收到 $2$ 与 $-2$，总和为零。取 $x=0$，这些正弦振幅给一支非零模式。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**解 31.5。** 对同一个能量式，所有端点为零的形式域包含在 Kirchhoff 形式域内，后者又包含在各边独立的 $H^1$ 的直和内。由极小极大原理，形式域扩大使同序本征值只降不升，因此 Dirichlet 的计数不大于 $N(k)$，而 Neumann 的计数不小于 $N(k)$。一条边上的 Dirichlet 波数为 $j\pi/\ell_e$、$j\ge1$，至多 $k$ 的个数为 $\lfloor k\ell_e/\pi\rfloor$。Neumann 另多 $j=0$ 一个，对各边相加即得两界，且 $k$ 恰为某个波数时按题意计入。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**解 32.1。** 将唯一来波的幅度取一，(32.2) 给反射系数 $2/3-1=-1/3$，两条向别的边的透射系数各为 $2/3$。模平方和为 $1/9+4/9+4/9=1$。一般地 $S_v$ 是对常向量不动、对其正交补取负的反射，故正交；反边矩阵 $R$ 是置换矩阵，实 $k$ 时 $T(k)$ 是模一对角矩阵。所以 $S\,T(k)R$ 为酉矩阵。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**解 32.2。** 度一顶点的散射系数是一，故
$$
U(k)=e^{ik\ell}\begin{pmatrix}0&1\\1&0\end{pmatrix},
\qquad \det(I-U(k))=1-e^{2ik\ell}.
$$
矩阵的奇次幂非对角，迹为零；第 $2j$ 次幂是 $e^{2ijk\ell}I$，迹为 $2e^{2ijk\ell}$。上半平面中将偶次项代入 (32.4)，得到 $\sum_{j\ge1}e^{2ijk\ell}/j=-\log(1-e^{2ik\ell})$，与直接行列式一致。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**解 32.3。** 度二时反射系数为零、向另一条边的透射系数为一，因此每个方向的振幅只沿循环顺序前进。两个方向各得一个带相位的循环置换块。每块的 $\det(I-U)$ 只有两个非零选择：全取对角的一，或全取循环的相位积，带总负号。故每块的因子是 $1-e^{ik\sum_e\ell_e}=1-e^{ikL_0}$，两块相乘得平方。插入度二顶点只将一个相位拆成两个相乘，并不改变循环相位积。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**解 32.4。** 在 $U(0)$ 的定点方程里，$C_b=A_{\bar b}$。对任一边，$A_b+A_{\bar b}$ 是两个端点共有的值，故在连通图上由同一个常数 $c$ 给出。选边方向并取 $j_e=A_b-A_{\bar b}$，形式通量条件是首点记 $j_e$、末点记 $-j_e$，各点求和为零。通常关联矩阵的秩为 $|V|-1$，故这些环流有 $|E|-|V|+1$ 个自由度；加上 $c$ 得所求。相反，在 (32.1) 中代入零时，两指数都等于一，反对称振幅不改变边函数。这些环流不是非零的零能振型，真正的零本征空间仍只含常数。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**解 32.5。** 初始有向边有 $|\mathcal B|$ 个，每步至多 $d_{\max}$ 个后继。一条长 $n$ 的闭游走的散射系数的模至多一，相位的模至多 $e^{-n\ell_{\min}\operatorname{Im}k}$，所以所有绝对项之和不超过 $\sum_{n\ge1}|\mathcal B|(d_{\max}e^{-\ell_{\min}\operatorname{Im}k})^n/n$，在假设下收敛。若原始游走有 $n_0$ 步、总长度 $L$、散射乘积 $a$，其第 $r$ 次重复有 $rn_0$ 步。迹中有 $n_0$ 个不同的循环起点代表，不是 $rn_0$ 个，因为隔 $n_0$ 步重启得到同一个有序边列。因此 (32.4) 中该重复的净系数为 $1/r$，总贡献为 $\sum_{r\ge1}(ae^{ikL})^r/r=-\log(1-ae^{ikL})$，取和 (32.4) 一致的分支。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**解 33.1。** $\alpha=0$ 时两端均为 Neumann，第一、第二谱值是 $0$、$(\pi/L)^2$。Dirichlet 型在 $v$ 取零, 另一端 Neumann，最低波数是 $\pi/(2L)$，故最低谱值 $(\pi/(2L))^2$ 在这两端值之间。两种边界的零特征函数结构也不同：只有双 Neumann 才保留非零常函数。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**解 33.2。** 粘前为双 Neumann 区间，前三个谱值是 $0,(\pi/L)^2,(2\pi/L)^2$，第四个是 $(3\pi/L)^2$。粘后是一条长度 $L$ 的圆周，自环顶点的连续与通量条件恰为周期的值与导数条件。第一谱值仍为零，第二、第三均为 $(2\pi/L)^2$。第二落在粘前第二至第三之间并取上端，第三落在粘前第三至第四之间并取下端。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**解 33.3。** 对常函数一，梯度项为零，Rayleigh 商是 $\alpha/|\Gamma|<0$，其中 $|\Gamma|$ 是总边长。任意二维候选子空间与零迹定义域至少有一维交，交上的梯度能量非负，所以第二谱值不能为负。若零迹型首项为零，其对应的单位特征函数逐边常值，由图的连通性和顶点连续性为全图同一个常数；在 $v$ 为零使它全零，与归一化矛盾。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**解 33.4。** 取自环坐标 $s\in[0,L]$，设 $u(s)=\sin(2\pi n s/L)$，$n=1,2,\ldots$。两端取值均为零，从 $v$ 沿这条边进入的两份导数分别为 $u'(0)=2\pi n/L$、$-u'(L)=-2\pi n/L$，和为零。因而它对任意 $\alpha$ 都满足顶点条件，谱值为 $(2\pi n/L)^2$。若顶点另接其他边，在那些边上一律取零也仍满足全部条件。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**解 33.5。** 一维 $H^1$ 函数可取绝对连续代表。对任意 $x\in[0,L]$，
$$
|u(0)|^2\le |u(x)|^2+2\int_0^L|u'||u|.
$$
在 $x$ 上平均并用 Cauchy–Schwarz、Young，第二项不超过 $\eta\|u'\|_2^2+\eta^{-1}\|u\|_2^2$，第一项平均为 $L^{-1}\|u\|_2^2$，正是所求。自环的每个端点都可单独用该区间坐标或反向坐标作同一估计，不需要它们是图上的不同顶点。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**解 34.1。** 在正谱预解点，归一解是 $w(s)=\cos(k(L-s))/\cos(kL)$，因为 $w(0)=1$ 且 $w'(L)=0$。从零端进入的导数给 $m(k^2)=k\tan(kL)$。若 $\lambda=-\kappa^2$，归一解换成 $w(s)=\cosh(\kappa(L-s))/\cosh(\kappa L)$，导数给 $m(-\kappa^2)=-\kappa\tanh(\kappa L)$。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**解 34.2。** 若 $\cos(kL)\ne0$，中心值归一到一后每条边都与上题相同，$m(k^2)=dk\tan(kL)$，故可见谱方程为 $dk\tan(kL)=\alpha$。若 $\cos(kL)=0$，每边写 $a_e\cos(ks)+b_e\sin(ks)$，外端的 Neumann 条件强迫 $a_e=0$，即中心值零。每条边的中心外出导数为 $kb_e$，故顶点条件是 $\sum_e b_e=0$。参数空间维数 $d-1$，是对任意 $\alpha$ 保留的模式。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**解 34.3。** 由于 $m'(\lambda)>0$，可在该点用反函数定理对分支求导，得 $d\lambda/d\alpha=1/m'(\lambda)=1/\|w_\lambda\|_2^2$。而 $u=w_\lambda/\|w_\lambda\|_2$ 可取为单位特征函数，$w_\lambda(v)=1$，所以右端就是 $|u(v)|^2$。若单位选相反符号也不改变平方。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**解 34.4。** 条件是 $w(0)=w(L)=1$，故 $w(s)=\cosh(\kappa(s-L/2))/\cosh(\kappa L/2)$。两份外出导数为 $w'(0)$ 与 $-w'(L)$，各等于 $-\kappa\tanh(\kappa L/2)$，所以 $m(-\kappa^2)=-2\kappa\tanh(\kappa L/2)$。当 $\alpha\to-\infty$，方程 $|\alpha|=2\kappa\tanh(\kappa L/2)$ 力迫 $\kappa\to\infty$，进而 $|\alpha|/(2\kappa)\to1$，负谱值首项为 $-\alpha^2/4$。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**解 34.5。** 两个函数分别是 $\cosh(\kappa(\ell-s))/\cosh(\kappa\ell)$ 和 $\sinh(\kappa(\ell-s))/\sinh(\kappa\ell)$。在输入端都取值一，且都满足 $u''=\kappa^2u$；远端分别满足导数为零或函数为零。因此与任意可行零边界变分的能量交叉项为零，证实为极小者。能量又等于 $[u u']_0^\ell=-u'(0)$，代入分别得到 $\kappa\tanh(\kappa\ell)$ 和 $\kappa\coth(\kappa\ell)$。当 $\kappa\to\infty$，两双曲函数均与一相差 $O(e^{-2\kappa\ell})$，把 (34.4) 两端相应展开便得结论。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**解 35.1。** 两面墙是坐标轴，群元素独立翻转两个坐标的符号。写一维高斯为 $g_t$，则 $G_t(x-y)=g_t(x_1-y_1)g_t(x_2-y_2)$。Dirichlet 镜像的符号是两次坐标符号的积，四项展开正好等于 $\prod_{i=1}^2[g_t(x_i-y_i)-g_t(x_i+y_i)]$；Neumann 四项均为正，给同样的因式乘积，只把两处减法改为加法。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**解 35.2。** 旋转角依次为 $0,2\pi/3,4\pi/3$，镜轴角为 $0,\pi/3,2\pi/3$（镜轴只需模 $\pi$ 读取）。Dirichlet 的三个旋转符号全正、三个反射符号全负。Neumann 六项全正。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**解 35.3。** 若 $S$ 是任一壁的反射，$G_t(Sx-gy)=G_t(x-S^{-1}gy)$，把群变量改成 $S^{-1}g$ 后，(35.1) 表明 $K_\chi(t;Sx,y)=\chi(S)K_\chi(t;x,y)$。在壁上 $Sx=x$，奇函数取零；偶函数在固定壁点的法向导数由镜射变号，故只能是零。两面壁由同一论证处理。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**解 35.4。** 逐项将 $x$ 换成 $g^{-1}x$，则积分域成为 $g^{-1}W_\alpha$，被积函数是 $G_t(x-y)$；这些域拼出除边界零测集以外的整个平面，故 Neumann 积分为平面上的高斯总质量一。Dirichlet 的反射扇区带负号，而每个开扇区的高斯积分严格为正，带号和比全正的和严格小，没有守恒。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**解 35.5。** 在第一象限用习题 35.1 的因式，$x=y=(a,b)$ 时
$$
K_{\rm D}(t;x,x)=\frac{(1-e^{-a^2/t})(1-e^{-b^2/t})}{4\pi t}.
$$
固定 $t>0$ 和 $b>0$，$a\downarrow0$ 时第一因子趋零，直接看到 $x_1=0$ 墙的零值（Dirichlet）条件。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**解 36.1。** 依次取 $m=2,3,4$，得到 $1/16,1/9,5/32$。表达式为 $(m-1/m)/24$，随 $m$ 严格增大，而 $m$ 增大意味着角度减小；因此在这些角度族内，角越小常数越大。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**解 36.2。** 对 $\alpha=\pi/3$，$j=1,2$ 时 $\sin^2(j\alpha)=3/4$。每项的极限为 $\alpha/(8\pi\cdot(3/4))=1/18$，两项合计 $1/9$，正是公式 $(3^2-1)/(24\cdot3)$。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**解 36.3。** 在上半平面，反射边界为 $y=0$，对角反射像衰减为 $e^{-y^2/t}$。在半圆内积掉横坐标所得宽度就是 $2\sqrt{R^2-y^2}$，故仍是 (36.1)，Dirichlet 取负、Neumann 取正。原像只给面积主项；没有非恒等旋转，反射项本身又无常数阶，因此没有角点项。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**解 36.4。** 区间长度 $a$ 的 Dirichlet 热迹小时间为 $a/\sqrt{4\pi t}-1/2$ 加指数小项（允许乘固定幂次），长度 $b$ 同理。两者相乘得到
$$
T_{\rm rect}(t)
=\frac{ab}{4\pi t}-\frac{2(a+b)}{8\sqrt{\pi t}}+\frac14+o(1).
$$
所以面积、真实周长系数与楔域核的预测相合，常数 $1/4$ 正是四个直角各 $1/16$ 的和。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**解 36.5。** 在镜像和的积分中置 $x=\sqrt t\,z$，$dx=t\,dz$ 正好抵消 $1/t$ 的热核因子，所有镜像指数只含 $z$，截取区也成为固定的 $|z|<c$，故整个积分不依赖 $t$。但 (36.2) 中 $R$ 固定，$R/\sqrt t$ 趋于无穷；这里它恒为 $c$。例如旋转项中的 $1-e^{-R^2\sin^2(j\alpha)/t}$ 此时是一个不趋于一的常数，固定半径的余项估计不能混用。

</div>


## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

**解 37.1。** 常权时对每个 $k\ge1$，两调和模式 $r^k\cos k\theta,r^k\sin k\theta$ 在边界的向外导数等于 $k$ 倍本身，故特征值 $k/c$、实重数二。常数给零；边界 Fourier 展开完备且能量按频率分开，所以没有遗漏。第一正值 $1/c$ 乘 $L=2\pi c$ 得 $2\pi$。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

**解 37.2。** $|\psi_a'(e^{i\theta})|=(1-a^2)/(1-2a\cos\theta+a^2)$，乘 $c$ 即得权。换到边界角 $\alpha=\arg\psi_a(e^{i\theta})$，有 $d\alpha=|\psi_a'|d\theta$，所以积分化成 $c\int_0^{2\pi}e^{i\alpha}\,d\alpha=0$，除以正常数 $L$ 仍为零。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

**解 37.3。** $\zeta\mapsto-\zeta$ 是转半圈，不是复共轭。$\zeta=e^{i\theta}$ 绕一周时，$-\zeta=e^{i(\theta+\pi)}$ 仍正向绕一周，绕数为一。若权的第一 Fourier 系数不为零，$F(0)$ 就不为零，例如 $w=1+\epsilon\cos\theta$ 且 $0<|\epsilon|<1$。绕数论证保证根可以在圆盘别处出现，不会要求质量原本就平衡。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

**解 37.4。** 因权不含第一谐波，两个坐标的边界加权平均均为零。它们的能量均为 $\pi$，分母分别为 $\pi(1+\epsilon/2)$ 与 $\pi(1-\epsilon/2)$。这里用到 $\cos^2\theta=(1+\cos2\theta)/2$、$\sin^2\theta=(1-\cos2\theta)/2$。取分母较大的试函数，得上界 $(1+|\epsilon|/2)^{-1}$。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

**解 37.5。** 共形映射 $z\mapsto Rz$ 保 Dirichlet 能量，且边界质量拉回为常权 $R$。因此第一正值 $1/R$，周长为 $2\pi R$，周长归一化值仍是 $2\pi$。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

**解 38.1。** 径向非零模式必须满足 $w_-A_-+w_+A_+=0$，可以选 $A=(w_+,-w_-)^{\mathsf T}$。线性插值导数为 $-(w_-+w_+)/(2T)$，故向外导数为 $(w_-+w_+)(1,-1)^{\mathsf T}/(2T)$。而 $WA=w_-w_+(1,-1)^{\mathsf T}$，所以广义特征值正是 (38.2)。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

**解 38.2。** 令 $g_0$ 为给定端值的方程 $g_0''=k^2g_0$ 的解。分部积分给能量 $[g_0g_0']_{-T}^T=A^{\mathsf T}D_k A$。任何其他可行函数为 $g_0+h$ 且 $h$ 两端为零；能量交叉项分部积分后为零，差额是 $\int((h')^2+k^2h^2)\,dt\ge0$。让较大频率的极小函数作较小频率的试验，降下 $(k_{\rm large}^2-k_{\rm small}^2)\int g^2\,dt>0$，故极小能量也随频率严格增大。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

**解 38.3。** $1\tanh1<1$；$e^3>5$ 使 $\tanh(3/2)>2/3$，故 $(3/2)\tanh(3/2)>1$。乘积严格递增，夹住唯一临界值。$T\downarrow0$ 时由 $\tanh T=T+O(T^3)$ 知 (38.3) 主项为 $4\pi T$；$T\to\infty$ 时最小项最终是 $1/T$，值为 $4\pi/T$。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

**解 38.4。** $\coth(\log3)=5/4$、$\operatorname{csch}(\log3)=3/4$，所以
$$
\det(D_1-\sigma W)=1-\frac{15}4\sigma+2\sigma^2.
$$
两根为 $(15\pm\sqrt{97})/16$。径向差动值为 $3/(2\log3)>1$，而角向的较小根至多 $1/3$（取同值端向量的 Rayleigh 商已等于 $1/3$）。因此第一正值是 $(15-\sqrt{97})/16$，正弦与余弦各出现一次。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

**解 38.5。** 临界式为 $T_0=\coth T_0$，故 $\cosh^2T_0+T_0^2=T_0^2\cosh^2T_0$，未缩放边界点的半径为 $T_0\cosh T_0$。缩放因子为 $1/(T_0\cosh T_0)$。原柱坐标的边界长度元为 $\cosh T_0\,d\theta$，所以两边的缩放后权均为 $1/T_0$。用 (38.3) 或径向差动值可得 $\sigma_1=1$。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

**解 39.1。** $k=2m$，故 (39.4) 给 $\sigma_{\cos}=2-\varepsilon+O(\varepsilon^2)$、$\sigma_{\sin}=2+\varepsilon+O(\varepsilon^2)$。对充分小的正 $\varepsilon$，余弦分支严格较低，因为二者之差的主项为 $2\varepsilon>0$。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

**解 39.2。** $k=m=3$，(39.7) 给 $\sigma_{\cos}=3+3\varepsilon^2/4+O(\varepsilon^3)$，$\sigma_{\sin}=3-3\varepsilon^2/4+O(\varepsilon^3)$。两个到达频率 $+3$、$-3$ 的模可经共同中间模零相互耦合，分母 $|0|-3=-3$，故有效矩阵的非对角元为 $-9/[4(-3)]=3/4$。丢掉平直 Fourier 常值模就会漏掉这一项；正本征函数只要求加权边界均值为零，不要求平直均值为零。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

**解 39.3。** $m=2$ 时系数的公共前因子为 $-1$。对 $k=3$，分母分别为三及 $|2-3|-2=-1$，所以 $c_{2,3}=-(1/3-1)=2/3$；对 $k=5$，分母为五及一，故 $c_{2,5}=-(1/5+1)=-6/5$。两种 $k$ 都不整除 $2m=4$，所以正负频率属于不同剩余类，复共轭交换，充分小幅度下两支在各自问题中完全相等。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

**解 39.4。** $k=2\ne6=2m$，一阶系数零；(39.6) 中两分母 $2$、$|3-2|-3=-2$ 倒数相消，故二阶系数也零。不过 $2\mid 6$，正负频率属于同一剩余类，余弦与正弦没有不同剩余类保护。只能从前两阶计算得到两支均为 $3+O(\varepsilon^3)$，不能凭这一事实证明完全等谱。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

**解 39.5。** $\rho_r$ 是 $\phi_r$ 的边界弧长伸缩率。共形不变的 Dirichlet 能量及边界换元使加权商与均匀商在 $f=g\circ\phi_r$ 的一一对应下相等，因此极小极大值全部相同。对应频率 $m$ 的实本征函数边界值为 $\operatorname{Re}(\phi_r(e^{i\theta})^m)$ 与 $\operatorname{Im}(\phi_r(e^{i\theta})^m)$；它们由均匀权的两本征函数复合得到，也可对能量型和质量型双线性配对换元验证。$m=1$ 时，$2r\cos\theta$ 的二阶贡献分别为 $+r^2,-r^2$，$2r^2\cos2\theta$ 的一阶贡献分别为 $-r^2,+r^2$，都抵消为零。

</div>

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

**解 40.1。** 若 $f_n\ne0$ 且 $f_{n+N}\ne0$，必须同时有 $|n|\le M$ 与 $|n+N|\le M$，从而 $N\le2M$，矛盾。故 (40.1) 的每项都零。但是 $\rho_N f$ 通常含 $n\pm N$ 的高频，$\Lambda f$ 仍只含原来频率，所以这些测试函数一般并不满足精确加权本征方程。质量型在某个试验子空间恰不改变，只给该子空间的 Rayleigh 商，不代表算子保持这一子空间。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

**解 40.2。** $\delta_N=(1/2)\sqrt{2/800}=1/40$。第一正均匀值 $\lambda_1=1$，所以 $\delta_N(\lambda_1+1)=1/20<1$，上界适用。代入 (40.3) 得 $20/21\le\sigma_{800,1}\le20/19$，仅凭这一通用估计并未给出更精确的下降方向。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

**解 40.3。** $N-m-m(1+|a|)=20-2-3=15>0$，故 (40.5) 给下降至多 $4(1/4)/(2\cdot15)=1/30$，即 $2-1/30\le\sigma\le2$。由 (40.6) 的首项近似为 $2-4(1/4)/(2\cdot20)=79/40$；这不是有限 $N$ 的精确频率，仍有高阶余项。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

**解 40.4。** 复共轭将 $e^{in\theta}$ 送到 $e^{-in\theta}$，因 $N>2m>0$，两个剩余类彼此不同。$\Lambda$ 的 Fourier 系数 $|n|$ 对变号不变，而密度是实值函数，故共轭与广义本征方程相容；共轭也是可逆等距（反线性）映射，两个子空间的能量及质量值完全相同。由 Rayleigh 商的极小极大原理或直接变换本征函数，两谱全同，特别第一值严格相等。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

**解 40.5。** $N>2m$ 时 (39.6) 为 $-m^2[1/N+1/(N-2m)]/4=-m^2/(2N)+O_m(N^{-2})$，乘小幅度平方后正与 (40.6) 的首项趋同。固定 $m=1,a=1/3$，(40.6) 给双频率 $1-1/(18N)+O(N^{-2})$。第 39 章控制的是在每个固定 $N$ 下幅度趋零，余项 $O(\varepsilon^3)$ 的常数可依赖 $N$，且固定幅度时它未明确随 $N$ 衰减。因此必须像第 40.4 节那样独立控制高频预解及余项，才有这条固定幅度的渐近式。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

**解 41.1。** 平均的平方为 $|H|^{-2}\sum_{h,k}\rho(hk)$，因每个元素出现 $|H|$ 次，恰为原平均。又幺正性使 $\rho(h)^*=\rho(h^{-1})$，在群中取逆只重排求和，所以平均自伴。平均的像被每个 $H$ 元素固定（左乘重排），而任一不变向量被平均保持，故为所述正交投影。有限维正交投影的迹就是像维数，因此重数为字符平均。一般群表示中的各矩阵不要求可交换，故无需同时对角化；上述论证完全依赖群乘法和幺正性。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

**解 41.2。** $aH$ 固定等价于 $a^{-1}ga\in H$；每个符合条件的陪集恰带来 $|H|$ 个满足该条件的 $a$。对每个属于 $\mathcal C(g)\cap H$ 的共轭值，送到它的 $a$ 数为 $|Z_G(g)|$（两个代表之左商中心化 $g$）。计数相除即 (41.3)。反推时先由单位元的置换迹 $[G:H]=[G:K]$ 得 $|H|=|K|$，否则 (41.3) 只保证各共轭类所占的比例相同；已知分母一样后即可得到实际数量相同。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

**解 41.3。** $g-I=E_{12}$ 的秩一，核维二，因此点集的固定向量有 $2^2-1=3$ 个；转置秩一样，线集也固定三条。对三循环 $h$，固定向量恰为三坐标相同的向量，核维一，非零仅 $(1,1,1)$，所以点集固定一个点；其转置为反方向三循环，固定空间仍维一，所以线集也固定一条。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

**解 41.4。** 首个基向量可选七个，第二个不能在首向量的一维张成内，有 $8-2=6$ 个选择；第三个不能在前两者的二维张成内，有 $8-4=4$ 个选择。总数 $7\cdot6\cdot4=168$。若固定首向量，则仅剩六乘四等于 24 种选择。若规定一个二维平面 $L_0$ 被保持，选它的一组固定基作为原基前两个向量，其像在 $L_0$ 内依次有 $3,2$ 种独立选择，第三个补基向量可任取平面外任一向量（四种），故同样 $3\cdot2\cdot4=24$。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

**解 41.5。** 对正规子群，若它与某个共轭类有非空交，则包含该整个共轭类。几乎共轭要求每类交数相同，所以对所有共轭类两者包含情况一致，得 $H=K$。单是大小相同不足以保证：在 $C_2\times C_2$ 中两个不同的二阶因子子群都正规同阶，但非平凡元素不同；群为阿贝尔，所以其共轭类各只有一个元素，两子群自然不几乎共轭。

</div>

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

**解 42.1。** $(B^{\mathsf T}B)_{pq}$ 数包含 $p,q$ 的共同平面。$p=q$ 有三个平面，$p\ne q$ 时两非零向量线性独立，唯一平面为二者张成。故 Gram 矩阵为 $2I+J$，特征值九（常数）、二（零均值）。计算
$$
(2I+J)(\tfrac12 I-\tfrac1{18}J)=I
$$
利用 $J^2=7J$；再右乘 $B^{\mathsf T}$ 并用 $JB^{\mathsf T}=3J$，给 (42.3)，因 $B$ 可逆，这确是双侧逆。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

**解 42.2。** 写 $v=v_0+v_\perp$，$v_0=P_0v$、$v_\perp=(I-P_0)v$。由 Gram 矩阵，$\|Bv_0\|=3\|v_0\|$、$\|Bv_\perp\|=\sqrt2\|v_\perp\|$，两像正交。故 $Uv=B(v_0/3+v_\perp/\sqrt2)$ 的范数平方为 $\|v_0\|^2+\|v_\perp\|^2=\|v\|^2$。每行三个一使 $Bv_0=3v_0$（按两个七标签空间的常数向量识别），所以归一化后保持常数不变。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

**解 42.3。** 对每个 $g$，
$$
\widetilde f_{gL}=\sum_{p\in gL} f_p
=\sum_{q\in L}f_{gq}
=\rho(g)\sum_{q\in L}f_q=\rho(g)\widetilde f_L.
$$
若基线标签 $L_0$ 处的函数为零，则传递性与上式使全部线分量为零。应用 $B^{-1}$ 恢复全部点分量即皆为零，故基点 $p_0$ 的原函数为零。下降操作因此不会把非零的原振型送成零。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

**解 42.4。** 设原商函数为 $f$，其提升在 $X$ 的范数平方为 $|H|\|f\|_{X/H}^2$；七分量族的范数平方为此量的七倍。$U$ 保持七分量总范数，而线分量的范数又全部一致且新商覆盖次数为 $|K|=|H|$，故下降后原商、新商范数相同。若七分量零均值，$B^{\mathsf T}B=2I+J$ 在这部分等于 $2I$（同样作用于以 $L^2(X)$ 向量为分量的直和），所以普通 $B$ 使整个族范数乘 $\sqrt2$，下降后新商的范数也乘 $\sqrt2$。常数族则乘三，普通 $B$ 不是幺正移植。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

**解 42.5。** $V$ 不变意味着 $V\,\rho(g)f=\rho(g)(Vf)$，而 $\Delta$ 本来等距不变，故 $\Delta+V$ 与所有群作用交换。按点标签形成七分量，$B$ 或 $U$ 的常数系数求和也交换该算子的逐分量作用，所获线标签族下降后就满足对应的 $\Delta+V$ 特征方程。若 $V$ 并不满足不变性，第一步交换关系已失败，甚至可能不下降到相应商面，因此不能照搬。微分形式上的外微分 $d$ 与拉回交换，又与固定矩阵的有限求和交换，故每次移植都和 $d$ 相容，给不同次数间自然的复形同构；再由等距作用和伴随可得到 Hodge Laplace 的谱相容性。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

**解 43.1。** $B^{-\mathsf T}=\begin{pmatrix}1/2&0\\-1/2&1\end{pmatrix}$，故 $L^*=\{(m/2,n-m/2):m,n\in\mathbb Z\}$，$V=2$。若 $m=0$ 且向量非零，平方长度至少一；若 $|m|\ge2$，第一坐标平方即至少一。若 $|m|=1$，第二坐标为半整数，最小绝对值 $1/2$，共有两个可能的 $n$ 对应每个 $m$，恰得四个平方长度 $1/2$ 的向量。因此第一正 Laplace 特征值 $2\pi^2$，重数四。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

**解 43.2。** 由长度平方相乘 $r^2$ 得 $\Theta_{rM}(q)=\Theta_M(q^{r^2})$。而 $\langle\xi,rv\rangle\in\mathbb Z$ 对所有 $v\in L$ 等价于 $r\xi\in L^*$，故 $(rL)^*=r^{-1}L^*$。代入 (43.5) 得 $Z_{T_{rL}}(t)=Z_{T_L}(t/r^2)$，周期伸长使所有正特征值下降一个 $r^{-2}$ 倍。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

**解 43.3。** 两级数平方的系数因子之差为 $1-(-1)^{m+n}$，同奇偶时为零、异奇偶时为二。因此所求子级数为 $\tfrac12(\theta_3(q)^2-\theta_4(q)^2)$，由 (43.7) 正是 $\theta_2(q^2)^2$；也可直接用 $(m,n)\leftrightarrow((m+n)/2,(m-n)/2)$ 将异奇偶点一一对应到两个半整数坐标。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

**解 43.4。** 对 $q^3$ 以下系数，$\theta_3(q)$ 与 $1+2q$、$\theta_4(q)$ 与 $1-2q$ 相同。四次幂作差，$q$ 系数为 $2\binom41 2=16$，$q^3$ 系数为 $2\binom43 2^3=64$。另一方面 $\theta_2(q)=2q^{1/4}(1+q^2+O(q^6))$，四次幂为 $16q(1+4q^2+O(q^4))$，所以两系数分别也是 $16,64$。这些有限数据不限制更高阶系数，真正的全谱对应依赖 (43.9) 对所有正参数成立。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

**解 43.5。** 标准格自对偶，最小正平方长度一恰有一个坐标为 $\pm1$，其余为零，故频率值 $4\pi^2$ 的重数为 $2d$。$d\ge2$ 时平方长度二可取两个不同坐标分别为 $\pm1$，其余为零，共 $4\binom d2$ 种，对应 $8\pi^2$。级数 $\Theta_{\mathbb Z^d}(q)=(1+2q+2q^4+\cdots)^d$ 的 $q$ 与 $q^2$ 系数正为上述两数。

</div>

## 第四十四章

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

**解 44.1。** 第一向量为 $h+0$，第二向量为整数偶和点，平方长度均为二；由偶性不可能有更短的非零向量。其内积为 $1/2+1/2=1$。第三向量减去 $h$ 后有七个坐标为 $-1$、一个为零，整数坐标和为奇数，故不在 $h+D_8$；它含半整数坐标，也不在 $D_8$。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

**解 44.2。** 整数平方长度四，只有一个坐标 $\pm2$ 或四个坐标 $\pm1$ 两种形态，都自动满足偶和。故数量是 $2\cdot8+2^4\binom84=16+1120=1136$。半整数部分最小平方长为二；若要四，必须有恰好一个坐标绝对值由 $1/2$ 变为 $3/2$，其平方增加二，不能有其他增量。任选该指标有八种；在每一种中有 $2^8$ 个符号组合，但改变任一非特殊坐标的符号会翻转对应整数向量的和的奇偶性，且是无固定点对合，因此恰有一半为偶和，即 $8\cdot2^7=1024$。总数为 $2160$。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

**解 44.3。** 对 $M$，平方长四的分配可以是 $(4,0),(2,2),(0,4)$，因分量平方长均偶。数量为 $2\cdot2160+240^2=61920$。对 $N$ 的整数部分，一个 $\pm2$ 或四个 $\pm1$ 的数目为 $32+16\binom{16}4=29152$；半整数部分最小平方长四，必须全取 $\pm1/2$，偶数负号有 $2^{15}=32768$ 种，故合计 $61920$。这核对了 (44.6) 的平方长度四系数。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

**解 44.4。** 整数最短向量为 $\pm e_i\pm e_j$，同命题 44.2 的支撑集证明（这里只需要至少三个指标）可知它们的子图连通。任取半整数最短向量 $u$，每个坐标均为 $\pm1/2$。选择不同的 $i,j$，令 $v=\operatorname{sgn}(u_i)e_i+\operatorname{sgn}(u_j)e_j$，它是整数最短向量，且 $\langle u,v\rangle=1$。故每个半整数顶点都连到已连通的整数子图。于是 $E_8$ 的最短向量图连通，而 $M$ 的两个非空族各自连通、跨族无边，恰有两个连通分量。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

**解 44.5。** 由 $M^*=M,N^*=N$，伸缩后的对偶格分别为 $r^{-1}M,r^{-1}N$，Theta 级数仍由 (44.6) 全等，故保持等谱。若有等距，引理 44.3 给 $Q(rM)=rN$，两边除以 $r$ 得 $QM=N$，与非正交图连通性相反。两对偶格的最小正平方长度均为 $2/r^2$，对应正特征值 $8\pi^2/r^2$，重数仍为 $480$。

</div>

## 第四十五章

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

**45.1 解。** $M^*=\ell^{-1}\mathbb Z$，基本体积 $\ell$。由 (45.1)，

$$
 \sum_{n\in\mathbb Z}e^{-\pi t\ell^2n^2}
 =\frac1{\ell\sqrt t}\sum_{n\in\mathbb Z}e^{-\pi n^2/(\ell^2t)}.
$$

$t\downarrow0$ 时右端零项等于 $\ell^{-1}t^{-1/2}$，其余项相对为 $O(e^{-c/t})$，故主项符合 (45.2)。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

**45.2 解。** 初始收敛区域有 $|rv|^{-2s}=r^{-2s}|v|^{-2s}$，逐项求和得所述等式，由亚纯延拓唯一性延及全平面（极点按亚纯意义）。在 $s=a=d/2$，留数乘 $r^{-2a}=r^{-d}$，与格基本体积乘 $r^d$ 后的 (45.7) 一致。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

**45.3 解。** 由于两个 $I$ 函数整，$s=0$ 时有 $I_M(0),V^{-1}I_{M^*}(a)$ 的有限值。第三项 $V^{-1}/(s-a)$ 取值为 $-V^{-1}/a$，第四项为极点 $-1/s$。故有限常数项为 $I_M(0)+V^{-1}I_{M^*}(a)-V^{-1}/a$，即下一章的 $C_M$。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

**45.4 解。** 因 $V=1$ 且 $M$ 与对偶正交等价，其 $\Lambda$ 相同，故 $\Lambda_M(s)=\Lambda_M(d/2-s)$。在 $s=d/4$ 无极点，两边求导得 $\Lambda_M'(d/4)=-\Lambda_M'(d/4)$，所以导数为零。但 $E_M(s)=\pi^s\Lambda_M(s)/\Gamma(s)$，对它求导时，全纯因子本身可能有非零导数且 $\Lambda_M(d/4)$ 也未必为零，故不能从上式单独推出 $E_M'$ 为零。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

**45.5 解。** 右半平面相等使亚纯延拓相等，故在同一极点 $d/2$ 的留数相等。由 (45.7) 两者基本体积 $V$ 必相等。若长度 Theta 和相等，直接作 Mellin 积分 (45.4) 得完成函数相等，再除 Gamma 因子即得 $E_M$ 相等，因此结论同样成立。

</div>

## 第四十六章

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

**46.1 解。** 周期乘三，正特征值除以九，热迹变为 $Z_{T_L}(t/9)$。谱 ζ 变成 $3^{2s}\zeta_{T_L}(s)$，所以零点仍是 $-1$。根据 (46.4)，去零模行列式乘九。二维体积也乘九，故 (46.5) 的归一量不变。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

**46.2 解。** 由 (46.4)，$\log\det{}'\Delta_{T_{rL}}=\log\det{}'\Delta_{T_L}+2\log r$，故对 $\log r$ 的导数为二。$\log(V_{rL}^{2/d})=(2/d)\log(r^dV_L)=2\log r+(2/d)\log V_L$，其导数也为二；相减得到归一量的对数导数为零。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

**46.3 解。** 此时 $V_L=1$，Theta 和 $\vartheta_{L^*}=\vartheta_L$，故 $I_{L^*}(0)=I_L(0)$。令 $a=d/2$，代入 (46.7) 得

$$
 \log\det{}'\Delta_{T_L}=\gamma-\log(4\pi)-I_L(0)-I_L(a)+1/a.
$$

两个积分从一到无穷且指数尾部可控。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

**46.4 解。** 周期 $2\pi$ 时谱值为 $n^2,\ n\ne0$，所以谱 ζ 是 $2\zeta_{\mathbb R}(2s)$，零点导数 $4\zeta_{\mathbb R}'(0)=-2\log(2\pi)$。行列式为 $(2\pi)^2=4\pi^2$。长度为三时由定理 46.4 得 $9$，与以 $3/(2\pi)$ 倍缩放的尺度律一致。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

**46.5 解。** 完全等谱使 (46.1) 在初始收敛区域逐项相等，从而延拓相同。式 (46.2) 留数相等给 $V_L$ 相等；零点导数相等给行列式相等。但行列式只记录亚纯函数在一点的一个导数，本章没有证明该标量能复原全部 ζ 函数或谱表。因此不能用已证结论从行列式相等逆推出完全等谱。

</div>

## 第四十七章

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

**解 47.1。** 此时 $x=1/2,y=2$，故特征值为 $\lambda_{m,n}=\pi^2((n-m/2)^2+4m^2)$。格平行四边形面积为二，要得到面积一须对两个周期同时乘 $2^{-1/2}$，特征值因此全乘二，正规化行列式按尺度律乘 $1/2$。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

**解 47.2。** $Z_0(0)=2\zeta_R(0)=-1$。$Z_1$ 的其他因子在零点有限，而 $1/\Gamma(s)$ 有一阶零点，故 $Z_1(0)=0$。同理 (47.3) 的积分和在零点全纯，$Z_2(0)=0$。三部分相加为负一，与扣除零模的 Epstein ζ 计算一致。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

**解 47.3。** 代入 $a=2,b=\pi$，公式 (47.6) 给 $\sqrt\pi/\pi\cdot e^{-4\pi}=e^{-4\pi}/\sqrt\pi$。在 Poisson 求和中 $b=\pi|k|$，积分只依赖 $k^2$ 且为严格正，公式中的 $b$ 由平方根取正值产生，所以负 $k$ 的贡献也具有同样正系数，不能写成 $1/k$ 让负半轴项改变符号。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

**解 47.4。** $y=1$ 已为单位面积，$q=e^{-2\pi}$。取前三个乘积因子给 $\mathcal D_3=e^{-\pi/3}\prod_{m=1}^3(1-q^m)^4$。由 (47.10) 乘四，$|\log\mathcal D-\log\mathcal D_3|\le4q^4/((1-q)(1-q^4))$。所有因子在零与一之间，故 $\mathcal D\le\mathcal D_3$，该界控制对数的截断差值。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

**解 47.5。** 由 (47.9)，$\log\mathcal D(iy)=\log y-\pi y/3+4\sum_{m\ge1}\log(1-e^{-2\pi my})$。用 (47.10) 取 $M=0$，其尾和绝对值为 $O(e^{-2\pi y}/(1-e^{-2\pi y})^2)=O(e^{-2\pi y})$，故得渐近式。线性负项占主导，行列式趋零；面积虽固定，周期比例无限退化使正规化谱行列式降低。

</div>

## 第四十八章

<div data-mb-solution="ch48-ex01-answer" data-mb-for="ch48-ex01">

**解 48.1。** 用第二格向量减两倍第一格向量，相当于 $\tau\mapsto\tau-2$，得到 $3i$，满足实部绝对值不超过 $1/2$ 且模大于一。再作模变换 $-1/\tau$，$3i$ 变为 $i/3$，所以 $\mathcal D(3i)=\mathcal D(i/3)$；后者不在标准基本区域，但代表同一归一化等距形状。

</div>

<div data-mb-solution="ch48-ex02-answer" data-mb-for="ch48-ex02">

**解 48.2。** 由 (48.4) 得 $y\mapsto H(0,y)$ 严格凹，且模变换的 $y$ 与 $1/y$ 对称使在一处导数为零，故在 $y>1$ 严格递减。于是 $\mathcal D(i)>\mathcal D(2i)>\mathcal D(3i)$。而 $\mathcal D(i/2)=\mathcal D(2i)$，因为两者通过 $-1/\tau$ 互换。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

**解 48.3。** 从 $\sum_{j\ge1}\varrho^j=\varrho/(1-\varrho)$ 出发，连续三次作用 $\varrho\,d/d\varrho$，其结果为 $\varrho(1+4\varrho+\varrho^2)/(1-\varrho)^4$。有理因子随正 $\varrho$ 增加（分子增加且分母减少），在 $1/200$ 处为 $(1+4/200+1/40000)/(199/200)^4$，直接通分比较小于 $11/10$，故在整个给定区间也严格小于该值。

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

**解 48.4。** 固定点方程为 $\tau^2-\tau+1=0$，上半平面的根为 $\tau_0=1/2+i\sqrt3/2$。复导数 $g'(\tau_0)=1/\tau_0^2=e^{-2\pi i/3}$。由模不变性 $H\circ g=H$ 在固定点求微分，得到实协向量 $dH$ 在该非平凡旋转的拉回下固定；其唯一固定的实协向量是零，所以两个偏导均为零。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

**解 48.5。** 面积为 $V$ 的格由面积一的相似格整体乘 $\sqrt V$ 得到，按尺度律其行列式恰乘 $V$。固定面积时这个因子对于所有形状相同，所以最优仍为六角格 $\tau_0$。实际去零模的最大行列式为 $V\mathcal D(\tau_0)=V(\sqrt3/2)|\eta(1/2+i\sqrt3/2)|^4$；若另外除以面积作无量纲归一化，则最大值只为 $\mathcal D(\tau_0)$。

</div>

## 第四十九章

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

**49.1 解。** $B_2(1/2)=-1/12$，且 $x=b=0$；所以前因子为 $e^{\pi/3}$，$m+1/2$ 的绝对值取 $j+1/2$ 两遍（$j\ge0$），故

$$
 \det\Delta_{1/2,0}=e^{\pi/3}
     \prod_{j=0}^\infty (1-e^{-4\pi(j+1/2)})^4.
$$

由 (49.1)，$\lambda_{mn}=\pi^2n^2+4\pi^2(m+1/2)^2$，最低值在 $n=0$、$m=0,-1$ 时取得，都是 $\pi^2$；重数为二，没有其他指数同时取得该值。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

**49.2 解。** 直接代入 $B_2(a)=a^2-a+1/6$，得 $B_2(1/3)=B_2(2/3)=-1/18$，$B_2(1/2)=-1/12$。当 $y=3$，指数前因子分别为 $e^{\pi/3},e^{\pi/3},e^{\pi/2}$。这只是整个行列式的一部分，不能仅比较此前因子便判断斜格所有相位的最优者。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

**49.3 解。** 正频带 ζ 值为两支 Hurwitz ζ 在零点的和，即零；其指数导数公式给 $4\sin^2(\pi/2)=4$。缩放周长使带内每个谱值除以 $r^2$，相应 ζ 函数乘 $r^{2s}$，零点导数因原零点值为零而不变，所以该频带行列式仍为四。此处没有需单独去除的零本征值。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

**49.4 解。** $x=0$ 时每个乘积因子都为 $1-2r_m\cos(2\pi b)+r_m^2$，其中 $r_m=e^{-2\pi|m+a|y}\in(0,1)$。若 $0\le b_1<b_2\le1/2$，则 cos 严格减少，因此各因子严格增加。乘积在两点正且收敛，有限乘积之比至少为选定一项的比值（严格大于一），取极限仍严格大于一。指数前因子与 $b$ 无关，故整体严格递增。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

**49.5 解。** 此时 $m=0$ 因子为 $4\sin^2(\pi b)$，除以 $4\pi^2b^2/y^2$ 后趋于 $y^2$。其余各项在 $b\to0$ 时由一致尾界允许交换极限，正负 $m$ 合并成 $\prod_{m\ge1}|1-e^{2\pi i m\tau}|^4$。乘前因子 $e^{-\pi y/3}$ 得极限 $y^2|\eta(\tau)|^4$，即无相位去零模行列式。整体缩放 $r$ 时全正谱行列式不变，但分母小本征值乘 $r^{-2}$，因此比值乘 $r^2$，与去零模行列式的缩放规律一致，毫无矛盾。

</div>

## 第五十章

<div data-mb-solution="ch50-ex01-answer" data-mb-for="ch50-ex01">

**50.1 解。** (50.4) 给零对数比值，因被积函数 $(H_\beta-H_\alpha)/t$ 为连续非负，积分为零迫使它在全部正时间为零（若某点为正，邻近有正积分）。故热迹相等。相位仍未必相同，例如 $H_\alpha=H_{-\alpha}$ 由 Fourier 指标 $\mu\mapsto-\mu$ 直接成立，而 $2\alpha\notin2\pi\Lambda^*$ 时这两个相位不等价。

</div>

<div data-mb-solution="ch50-ex02-answer" data-mb-for="ch50-ex02">

**50.2 解。** $Z_\alpha^*(s)=Z_\alpha(s)-|\alpha|^{-2s}$，故 $Z_\alpha^*(0)=0-1=-1$。在保持绕行相位的整体线性缩放 $r$ 下两类谱均除以 $r^2$，对应正规化 ζ 均乘 $r^{2s}$。全谱原零点值为零，行列式不变；去模原零点值为负一，零点导数多 $-2\log r$，行列式恰乘 $r^2$。

</div>

<div data-mb-solution="ch50-ex03-answer" data-mb-for="ch50-ex03">

**50.3 解。** 圆周全正谱 ζ 为 $(L/2\pi)^{2s}[\zeta_H(2s,a)+\zeta_H(2s,1-a)]$，零点值零、导数 $-2\log(2\sin\pi a)$，故 $\det\Delta_a=4\sin^2(\pi a)$。唯一趋零值为 $(2\pi a/L)^2$，行列式除以此后趋 $L^2$，与第 46 章的去零模圆周值及 (50.6) 相符。

</div>

<div data-mb-solution="ch50-ex04-answer" data-mb-for="ch50-ex04">

**50.4 解。** 三向量分别逐坐标非减且相邻有严格增加；皆非平凡，故依推论 50.4 行列式严格依次增加。在正方形情形，交换两坐标是保持格的欧氏等距，(50.7) 中两个相同边长的因子交换而热迹不变，由 (50.4) 得后两个指定相位 $(1/2,1/4),(1/4,1/2)$ 的行列式相等。一般边长不等时此交换论证不保证相等。

</div>

<div data-mb-solution="ch50-ex05-answer" data-mb-for="ch50-ex05">

**50.5 解。** $y=1,x=0,a=b=1/2$，最大行列式为

$$
 D_{\max}=e^{\pi/6}\prod_{j=0}^\infty(1+e^{-2\pi(j+1/2)})^4 .
$$

两项 $m=0,-1$ 对应 $j=0$，故截断为 $D_1=e^{\pi/6}(1+e^{-\pi})^4$。因 $\log(1+u)\le u$ 对 $u>0$，余下因子使

$$
 0\le\log(D_{\max}/D_1)
 \le4\sum_{j=1}^\infty e^{-2\pi(j+1/2)}
 =\frac{4e^{-3\pi}}{1-e^{-2\pi}} .
$$

推论 50.4 已证明此点在固定正方形格的相位空间中为唯一最大者。

</div>

## 第五十一章

<div data-mb-solution="ch51-ex01-answer" data-mb-for="ch51-ex01">

**51.1 解。** Euclidean 坐标下 $j=1,u_0=1$。若 $u_{k-1}$ 常值，$(\Delta-c)u_{k-1}=-cu_{k-1}$，由 (51.4) 积分权 $s^{k-1}$ 给 $u_k=-cu_{k-1}/k$。归纳得到 $u_k=(-c)^k/k!$，所以各阶正好为 $e^{-tc}$ 的 Taylor 系数。

</div>

<div data-mb-solution="ch51-ex02-answer" data-mb-for="ch51-ex02">

**51.2 解。** $\partial_tG=G(-n/(2t)+r^2/(4t^2))$。径向微分或链式法则给 $\Delta G=G(-\Delta r^2/(4t)+|\nabla r^2|^2/(16t^2))$；$|\nabla r^2|^2=4r^2$，故二次时间负幂项消掉，差为 $G(\Delta r^2-2n)/(4t)=G r\partial_r\log j_y/(2t)$，即 (51.1)。

</div>

<div data-mb-solution="ch51-ex03-answer" data-mb-for="ch51-ex03">

**51.3 解。** $N-n/2=4-2=2$，残余核的上界为 $Cs^2$。半群估计给误差为 $O(\int_0^t s^2ds)=O(t^3)$，乘 $(4\pi t)^2$ 后为 $O(t^5)$，恰为四阶括号展开后的下一个余项阶数。

</div>

<div data-mb-solution="ch51-ex04-answer" data-mb-for="ch51-ex04">

**51.4 解。** 单位 $S^2$ 面积 $4\pi$，标量曲率二。由 (51.10)，热迹为 $(4\pi t)^{-1}(4\pi+t\cdot4\pi/3+O(t^2))=t^{-1}+1/3+O(t)$；常势 $c$ 时一次括号项减 $4\pi c$，故常数项变为 $1/3-c$。也可用全谱平移使热迹乘 $e^{-tc}$ 核对。

</div>

<div data-mb-solution="ch51-ex05-answer" data-mb-for="ch51-ex05">

**51.5 解。** 无势时 $\widetilde H=a^{-2}H$，所以新热迹为旧热迹在 $a^{-2}t$ 的值。代入 (51.10) 得 $(4\pi t)^{-n/2}[a^n|M|+t a^{n-2}\int\operatorname{Scal}/6+O(t^2)]$，由渐近系数唯一性，新体积为 $a^n|M|$、新总标量曲率为 $a^{n-2}\int\operatorname{Scal}$，与曲率逐点按 $a^{-2}$ 缩放一致。

</div>

## 第五十二章

<div data-mb-solution="ch52-ex01-answer" data-mb-for="ch52-ex01">

**52.1 解。** 对 (52.2) 关于 $x$ 求一次导数带出 $s$，再令 $x=y$ 得 $-\nabla V(y)\int_0^1s\,ds=-\nabla V(y)/2$。求二次导数带出 $s^2$，取迹得 $-\Delta V(y)/3$。若直接对 $u_1(y,y)=-V(y)$ 求导，相当于两变量一起变化，会得 $-\nabla V$ 与 $-\Delta V$，无法代入输运递推的第一变量导数。

</div>

<div data-mb-solution="ch52-ex02-answer" data-mb-for="ch52-ex02">

**52.2 解。** 所有 $V$ 空间导数为零，所以 $u_2=c^2/2,u_3=-c^3/6$。连同 $u_0=1,u_1=-c$，正是 $e^{-tc}=1-ct+c^2t^2/2-c^3t^3/6+O(t^4)$。

</div>

<div data-mb-solution="ch52-ex03-answer" data-mb-for="ch52-ex03">

**52.3 解。** $\int V=4\pi,\ \int V^2=2\pi\cdot4+\pi=9\pi,\ \int V^3=2\pi\cdot8+3\pi\cdot2=22\pi,\ \int|V'|^2=9\pi$。故括号中三项系数依次为 $-4\pi,9\pi/2,-(22\pi/6+9\pi/12)=-53\pi/12$。

</div>

<div data-mb-solution="ch52-ex04-answer" data-mb-for="ch52-ex04">

**52.4 解。** 设 $c=\int V/|T|$，题设给 $\int(V-c)^2=\int V^2-(\int V)^2/|T|=0$，由连续性及实值平方非负，得 $V\equiv c$。记括号一次系数为 $A_1=-\int V$，二次系数为 $A_2=\tfrac12\int V^2$，则该等号是 $2|T|A_2=A_1^2$，一般 Cauchy 不等式给 $\ge$。热迹可以独立核查等号而不求本征函数。

</div>

<div data-mb-solution="ch52-ex05-answer" data-mb-for="ch52-ex05">

**52.5 解。** 前两项相同给 $c=\widetilde c,a^2=\widetilde a^2$。三次矩 $2\pi c^3+3\pi c a^2$ 因之前等式相同，故第三系数相同迫使梯度能量 $\pi k^2 a^2=\pi\widetilde k^2\widetilde a^2$，由振幅非零及频率正整数得 $k=\widetilde k$。振幅符号不必相同：平移 $\theta\mapsto\theta+\pi/k$ 把 $\cos(k\theta)$ 变成负值，产生酉等价的算子，全部谱系数及全谱均不变。

</div>

## 第五十三章

<div data-mb-solution="ch53-ex01-answer" data-mb-for="ch53-ex01">

**53.1 解。** $(\sinh r\,u)''=\sinh r\,u''+2\cosh r\,u'+\sinh r\,u$，减去 $\sinh r\,u$ 后正好为 $\sinh r(u''+2\coth r\,u')$。在欧氏三维，$(rv)''=rv''+2v'$。取 $u=rv/\sinh r$，则双曲式给 $\sinh r\,\Delta u=(rv)''-rv=r(\Delta_{\mathbb R^3}^{\rm rad}v-v)$，除以 $\sinh r$ 即得所求。

</div>

<div data-mb-solution="ch53-ex02-answer" data-mb-for="ch53-ex02">

**53.2 解。** 分部积分给 $\int_0^\infty r\sinh r\,e^{-r^2/(4t)}dr=2t\int_0^\infty\cosh r\,e^{-r^2/(4t)}dr$。右端积分为全轴偶函数积分的一半，由配方 $-r^2/(4t)\pm r=-(r\mp2t)^2/(4t)+t$，全轴两项积分均为 $2\sqrt{\pi t}\,e^t$，取 $\cosh$ 的平均再除以二得到 $\sqrt{\pi t}\,e^t$。乘 $2t$ 为 $2\sqrt\pi t^{3/2} e^t$。进而总质量 $4\pi(4\pi t)^{-3/2}e^{-t}\cdot2\sqrt\pi t^{3/2}e^t=1$。

</div>

<div data-mb-solution="ch53-ex03-answer" data-mb-for="ch53-ex03">

**53.3 解。** $r>0$ 固定时，$\log K_t(r)=-\frac32\log(4\pi t)-t-r^2/(4t)+\log(r/\sinh r)$，故导数为 $-\frac3{2t}-1+\frac{r^2}{4t^2}$。在 $r=0$ 取连续值，导数为 $-\frac3{2t}-1$，始终负。

</div>

<div data-mb-solution="ch53-ex04-answer" data-mb-for="ch53-ex04">

**53.4 解。** 对角括号为 $e^{-t}=1-t+t^2/2-t^3/6+O(t^4)$，前三个非零阶数系数为 $-1,1/2,-1/6$。双曲三维的截面曲率均为负一，标量曲率是 $3\cdot2\cdot(-1)=-6$，故 $-1=\operatorname{Scal}/6$。

</div>

<div data-mb-solution="ch53-ex05-answer" data-mb-for="ch53-ex05">

**53.5 解。** $r\ge\epsilon$ 且 $8t\le\epsilon$ 时，$\sinh r\le e^r/2$，且 $r\le r^2/(8t)$，因此总逆尾质量上界为 $2\pi(4\pi t)^{-3/2}e^{-t}\int_\epsilon^\infty r e^{-r^2/(8t)}dr=2\pi(4\pi t)^{-3/2}e^{-t}(4t)e^{-\epsilon^2/(8t)}$。等于 $(\pi t)^{-1/2}e^{-t-\epsilon^2/(8t)}$，在 $t\downarrow0$ 时趋零，确立初始点源集中性。

</div>

## 第五十四章

<div data-mb-solution="ch54-ex01-answer" data-mb-for="ch54-ex01">

**54.1 解。** 对 $X$ 求 $z$ 导数，前两分量变为 $\cosh\rho\sinh z,\cosh\rho\cosh z$，Lorentz 范数平方为 $\cosh^2\rho$。$\theta$ 导数在末两分量，范数平方为 $\sinh^2\rho$。径向导数的范数平方为 $-\sinh^2\rho+\cosh^2\rho=1$，三个偏导交叉内积均为零。计算 $-\langle X(\rho,z,\theta),X(\rho,z+\ell,\theta+\alpha)\rangle_L$ 得 $\cosh^2\rho(\cosh z\cosh(z+\ell)-\sinh z\sinh(z+\ell))-\sinh^2\rho\cos\alpha=\cosh^2\rho\cosh\ell-\sinh^2\rho\cos\alpha$。

</div>

<div data-mb-solution="ch54-ex02-answer" data-mb-for="ch54-ex02">

**54.2 解。** 第 $k$ 次幂的长度 $kL$，角度仍零，中央化子正生成元长度仍 $L$。故 $I_{\gamma^k}(t)=L\,e^{-t-k^2L^2/(4t)}/[2(\cosh(kL)-1)\sqrt{4\pi t}]$。原始长度不随迭代次数乘 $k$，因为基本域仍应按最小生成元作商。

</div>

<div data-mb-solution="ch54-ex03-answer" data-mb-for="ch54-ex03">

**54.3 解。** 两项有相同轨道指数 $e^{-t-L^2/(4t)}$ 和原始长度 $L$。旋转零的系数 $L/[2(\cosh L-1)]$，半周旋转的为 $L/[2(\cosh L+1)]$，故前者更大，比为 $(\cosh L+1)/(\cosh L-1)>1$。

</div>

<div data-mb-solution="ch54-ex04-answer" data-mb-for="ch54-ex04">

**54.4 解。** 首项指数 $-1/t=-4/(4t)$ 给长度 $2$，归一化后首项系数为三。减去 $3e^{-1/t}$，下一项指数 $-9/(4t)$ 给长度三、总权四。余项指数 $-4/t=-16/(4t)$ 比上述两项衰减更快，故不改变两个极限。

</div>

<div data-mb-solution="ch54-ex05-answer" data-mb-for="ch54-ex05">

**54.5 解。** 去掉最短长度全部共轭类的总贡献后，仍是所有其它类的正系数指数和，对固定 $t_0$ 的和有限。若其全为空则函数零；否则长度局部有限保证有新的最小长度，用相同夹逼和支配收敛即可求得它和总权。逆元素可能对应不同的群共轭类（本例保向无固定点的群中，反向轴且共轭到逆元素的等距若存在会在轴上固定一点，故非平凡元素与其逆不共轭）。幂迭代具有完整长度与原始长度不同的情况；求和不应将它们与原始类合并或误将完整长度写作中央化子基本域长度，否则系数及指数都会错。

</div>

## 第五十五章

<div data-mb-solution="ch55-ex01-answer" data-mb-for="ch55-ex01">

**55.1 解。** $e^{-\ell}=1/2$，$e^{i\alpha}=i$，左侧 $(1-i/2)(1+i/2)=5/4$。$\cosh(\log 2)=(2+1/2)/2=5/4$ 且 $\cos\alpha=0$，故右侧也为 $5/4$。原始类的 $\ell_{\gamma,0}=\ell_\gamma=\log2$，因此 $c_\gamma=(\log2)/(5/2)=2\log2/5$。

</div>

<div data-mb-solution="ch55-ex02-answer" data-mb-for="ch55-ex02">

**55.2 解。** 对该原始类的 $(j,k)$ 因子展开对数，先对幂指数 $m$ 再对 $j,k$ 求和。得 $-\sum_{m\ge1}e^{-sm\ell_P}/[m(1-e^{-m\ell_P+im\alpha_P})(1-e^{-m\ell_P-im\alpha_P})]$。分母中的相位乘积由 (55.1) 化为 $2e^{-m\ell_P}D_{P^m}$，故每项成为 $-(1/m)e^{-(s-1)m\ell_P}/(2D_{P^m})$。由于 $c_{P^m}/\ell_{P^m}=\ell_P/(2D_{P^m}m\ell_P)=1/(2mD_{P^m})$，与 (55.3) 的对应部分完全相同，所用四重求和在初始半平面绝对收敛。

</div>

<div data-mb-solution="ch55-ex03-answer" data-mb-for="ch55-ex03">

**55.3 解。** 对实 $s>2$，(55.4) 给导数 $\sum c_\gamma e^{-(s-1)\ell_\gamma}>0$，而二阶导数为 $-\sum \ell_\gamma c_\gamma e^{-(s-1)\ell_\gamma}<0$（所有系数、长度正，且存在非平凡类）。固定任一 $s_0>2$，用该处的绝对收敛对数和支配 $s\ge s_0$ 的和，逐项趋于零，故 $\log Z_M(s)\to0$，$Z_M(s)\to1$。

</div>

<div data-mb-solution="ch55-ex04-answer" data-mb-for="ch55-ex04">

**55.4 解。** 令 $\psi=t^{-1/2}e^{-a^2t-\ell^2/(4t)}$。计算 $\partial_\ell^2\psi=(-1/(2t)+\ell^2/(4t^2))\psi=\partial_t\psi+a^2\psi$。在固定 $\ell>0$ 的紧邻域，微分产生的 $t^{-1},t^{-2}$ 因子被两端指数衰减一致控制。积分得 $F''=a^2F+[\psi]_{0}^{\infty}=a^2F$；因 $\ell>0$，下端点的 $e^{-\ell^2/(4t)}$ 压倒 $t^{-1/2}$，上端 $e^{-a^2t}$ 衰减，边界均为零。$F$ 趋零且 $F(0)=\sqrt\pi/a$，于是 $F=(\sqrt\pi/a)e^{-a\ell}$。

</div>

<div data-mb-solution="ch55-ex05-answer" data-mb-for="ch55-ex05">

**55.5 解。** $a=2,b=3$，故迹为 $|M|/(4\pi)+Z_M'(3)/(4Z_M(3))-Z_M'(4)/(6Z_M(4))$。谱侧每项为 $1/(\lambda_j+3)-1/(\lambda_j+8)=5/[(\lambda_j+3)(\lambda_j+8)]>0$，因此这个组合严格为正。该级数按 Weyl 律绝对收敛。

</div>

## 第五十六章

<div data-mb-solution="ch56-ex01-answer" data-mb-for="ch56-ex01">

**56.1 解。** $\Gamma(1/2)=(-1/2)\Gamma(-1/2)$，故 $\Gamma(-1/2)=-2\sqrt\pi$；再由 $\Gamma(-1/2)=(-3/2)\Gamma(-3/2)$ 得 $\Gamma(-3/2)=4\sqrt\pi/3$。因 $1/\Gamma(w)=w+O(w^2)$，零点导数为 $|M|a^3(4\sqrt\pi/3)/(8\pi^{3/2})=|M|a^3/(6\pi)$。行列式定义是 $\exp(-\zeta'(0))$，所以相应指数取负。

</div>

<div data-mb-solution="ch56-ex02-answer" data-mb-for="ch56-ex02">

**56.2 解。** 对 (55.6) 求 $\ell$ 导数，得到 $-(\ell/2)\int_0^\infty t^{-3/2}e^{-a^2t-\ell^2/(4t)}dt=-\sqrt\pi e^{-a\ell}$；除以 $-\ell/2$ 即是 (56.4)。在几何热项乘 $1/t$ 的积分中，此值再乘 $c_\gamma/\sqrt{4\pi}$，得到 $(c_\gamma/\ell_\gamma)e^{-a\ell_\gamma}$，于是行列式的几何对数（取负号后）恰为 (55.3)。

</div>

<div data-mb-solution="ch56-ex03-answer" data-mb-for="ch56-ex03">

**56.3 解。** $dc/ds=2(s-1)=2a$，$da/dc=1/(2a)$，故对数行列式关于 $c$ 的导数是 $-|M|a/(4\pi)+Z_M'(s)/(2aZ_M(s))$。换参数 $r$ 的同式用 $b$ 替代 $a$，前者减后者得 $|M|(b-a)/(4\pi)+Z_M'(s)/(2aZ_M(s))-Z_M'(r)/(2bZ_M(r))$，与 (55.7) 完全一致。单个导数是正规化的量，不是普通迹。

</div>

<div data-mb-solution="ch56-ex04-answer" data-mb-for="ch56-ex04">

**56.4 解。** $s(s-2)/(s-2)=s\to2$，因此所求极限为 $2e^{|M|/(6\pi)}\det'_\zeta A$。同体积的两个流形中这一正比例系数相同，所以两极限之比就是去零行列式 $\det'_\zeta A/\det'_\zeta A'$ 之比。

</div>

<div data-mb-solution="ch56-ex05-answer" data-mb-for="ch56-ex05">

**56.5 解。** 对数导数相同，故 (55.4) 的正指数和相同。令 $x=s-1\to\infty$，从和的对数斜率读出最短长度，乘相应指数后取极限读出该长度的总系数；其余长度逐次剥离，绝对收敛使每步可由固定 $x_0>1$ 的收敛级数支配。长度离散且有限区间只有有限类，故得到所有不同长度和各自总系数。相同体积及这些总权代入 (54.8)，得到相同 $\Theta(t)$。谱也是离散且有限区间有限重数，由 $t\to\infty$ 从正指数和 $\Theta(t)=\sum e^{-t\lambda_j}$ 逐一恢复最小本征值及重数，再减去已确定项。于是所有 Laplace 本征值连同重数一致。

</div>
