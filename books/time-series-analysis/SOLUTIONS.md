# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 按定义 1.1，两步滞后 $(L^2x)_t=x_{t-2}$ 在 $t=3,4,5$ 处可算，依次为 $5,9,13$。一阶差分在 $t=2,3,4,5$ 处可算，依次为 $4,4,-2,4$。对这四项再做一阶差分，得到二阶差分在 $t=3,4,5$ 处的值 $0,-6,6$。例如，$(\Delta^2x)_4=(-2)-4=-6$。

记 $d_j=(\Delta x)_j$。对每个 $2\le t\le n$，
$$
\sum_{j=2}^t d_j=\sum_{j=2}^t(x_j-x_{j-1})=x_t-x_1,
$$
所以 $x_t=x_1+\sum_{j=2}^t d_j$。这个公式确定了每一项，而且构造出的记录确实具有给定差分，因为相邻两项相减只留下最后一个加项。若不知道 $x_1$，任意两个首项的差都会原样传到各个时刻。因此，具有同一组一阶差分的记录恰好只相差一个逐项相同的常数。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 两类时刻的取值分布都关于零对称，所以均值为零。偶数时刻有 $e_t^2=1$；奇数时刻有
$$
\mathbb E[e_t^2]=0\cdot\frac12+2\cdot\frac14+2\cdot\frac14=1.
$$
于是各时刻方差都为 $1$。独立性已知，由定义 1.4 和命题 1.5，$e$ 是方差为 $1$ 的白噪声。但它不是独立同分布噪声，因为 $\mathbb P(e_t=0)$ 在偶数时刻为零，在奇数时刻为 $1/2$。

$V_t$ 有界，且所有时刻的均值都为 $1$。偶数时刻 $V_t$ 恒等于 $1$，方差为零；奇数时刻 $V_t$ 以相同概率取 $0$ 或 $2$，方差是 $\frac12(0-1)^2+\frac12(2-1)^2=1$。因此 $V$ 在滞后零处的协方差随时刻变化，按定义 1.3 不弱平稳。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 由定义 1.1，$D_t=X_t-X_{t-1}$。由 $(a-b)^2\le 2a^2+2b^2$ 及 $X$ 的有限二阶矩条件，$D_t$ 也有有限二阶矩。$X$ 的均值不随时刻改变，故 $\mathbb E D_t=\mathbb E X_t-\mathbb E X_{t-1}=0$。用 1.2 节的协方差双线性和定义 1.3，有
$$
\begin{aligned}
\operatorname{Cov}(D_t,D_{t+h})
={}&\operatorname{Cov}(X_t,X_{t+h})
-\operatorname{Cov}(X_t,X_{t+h-1})\\
&-\operatorname{Cov}(X_{t-1},X_{t+h})
+\operatorname{Cov}(X_{t-1},X_{t+h-1})\\
={}&\gamma_X(h)-\gamma_X(h-1)-\gamma_X(h+1)+\gamma_X(h).
\end{aligned}
$$
右端只依赖 $h$，所以 $D$ 弱平稳，且其自协方差正是所给公式。

逆向推论不成立。取题中的 $X_t=tZ$，则各时刻均值都是零，但 $\operatorname{Var}(X_t)=t^2$，在 $t=0$ 和 $t=1$ 处不同。另一方面，$D_t=tZ-(t-1)Z=Z$ 对每个 $t$ 都成立。$D$ 的均值为零，所有时刻均有有限二阶矩，且对任意 $t,h$ 都有 $\operatorname{Cov}(D_t,D_{t+h})=\operatorname{Var}(Z)=1$，所以 $D$ 弱平稳。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 由命题 1.8，所求参数满足
$$
(1+\theta^2)\sigma^2=5,\qquad \theta\sigma^2=2.
$$
第二式给出 $\sigma^2>0$、$\theta>0$ 和 $\sigma^2=2/\theta$。代入第一式得到 $2\theta^2-5\theta+2=(2\theta-1)(\theta-2)=0$，故候选参数恰为
$$
(\theta,\sigma^2)=\left(\frac12,4\right),\qquad (2,1).
$$
对任一组，取相互独立且等概率取 $\pm1$ 的随机符号 $R_t$，令 $e_t=\sqrt{\sigma^2}\,R_t$。它是零均值、方差为 $\sigma^2$ 的独立同分布噪声，依命题 1.5 是白噪声。将两组参数分别代回命题 1.8 的公式，均得 $\gamma(0)=5$、$\gamma(1)=2$，因此两组都能实现。

一般地，由命题 1.8 和 $\sigma^2\ge0$，
$$
\gamma(0)-2|\gamma(1)|
=\sigma^2(1+\theta^2-2|\theta|)
=\sigma^2(|\theta|-1)^2\ge0.
$$
所以等号成立当且仅当 $\sigma^2=0$ 或 $|\theta|=1$。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 例题 1.6 已验证 $e$ 是白噪声，故可用命题 1.8。取 $\theta=1$、$h=2$，即得 $\operatorname{Cov}(X_t,X_{t+2})=0$。

由 $X_t=A(R_t+R_{t-1})$，事件 $\{|X_t|=4\}$ 恰在 $A=2$ 且 $R_t=R_{t-1}$ 时发生。两个独立符号相同的概率是 $1/2$，所以该事件的概率为 $1/4$；$\{|X_{t+2}|=4\}$ 的概率也为 $1/4$。要让两件事同时发生，需要 $A=2$，并且两对符号各自相同。两对符号没有共用下标，它们又都独立于 $A$，故联合概率为
$$
\frac12\cdot\frac12\cdot\frac12=\frac18,
$$
不等于边际概率的乘积 $1/16$。因此两个输出变量不独立。

改成 $A=1$ 后，两个输出分别是两对不相交的符号之和。设 $N(u)$ 是两符号之和等于 $u$ 的有序取法数，则 $X_t=u$ 的概率为 $N(u)/4$，$X_{t+2}=v$ 的概率为 $N(v)/4$。四个符号的每种取法等概率，故两式同时成立的概率为 $N(u)N(v)/16$，正是两个边际概率的乘积。两个输出都只有有限个可能值，对任意取值集合求和也得到概率的乘积分解，所以它们独立。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1。** 输入零均值弱平稳，系数只有 $a_0=2$、$a_2=-1$ 两项非零。按命题 2.2，同一位置的配对贡献 $(2^2+(-1)^2)\gamma_X(h)$，两个不同位置的配对各带系数 $-2$。所以
$$
\gamma_Y(h)=5\gamma_X(h)-2\gamma_X(h+2)-2\gamma_X(h-2).
$$
代入题设的值，
$$
\gamma_Y(0)=5\cdot5=25,\qquad
\gamma_Y(3)=-2\gamma_X(1)=-4.
$$
再由命题 2.4，注意两个下标次序所对应的滞后不同：
$$
\begin{aligned}
\gamma_{YX}(1)&=2\gamma_X(1)-\gamma_X(-1)=4-2=2,\\
\gamma_{XY}(1)&=2\gamma_X(1)-\gamma_X(3)=4-0=4.
\end{aligned}
$$
$Y_{t+3}$ 使用时刻 $t+3,t+1$，$Y_t$ 使用时刻 $t,t-2$，两组没有共同的时刻。但 $X_{t+1}$ 与 $X_t$ 的协方差为 $2$，它们在两份输出中的系数分别为 $-1$ 和 $2$，正好贡献了 $-4$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2。** 白噪声方差为 $2$，故命题 2.5 给出 $\gamma_{XY}(h)=2a_{-h}$。三个非零值分别确定
$$
a_{-1}=1,\qquad a_1=-1,\qquad a_2=2,
$$
其余系数全为零。特别地，$a_{-1}$ 对应的是 $X_{t+1}$，所以 $Y_t=X_{t+1}-X_{t-1}+2X_{t-2}$。

由同一命题，$\gamma_Y(0)=2(1^2+(-1)^2+2^2)=12$。在正滞后 $1,2,3$ 上，恰好各有一对非零系数的位置相隔相应的步数：
$$
\begin{aligned}
\gamma_Y(1)&=2a_2a_1=-4,\\
\gamma_Y(2)&=2a_1a_{-1}=-2,\\
\gamma_Y(3)&=2a_2a_{-1}=4.
\end{aligned}
$$
由命题 2.2，$Y$ 弱平稳，其自协方差在负滞后上由偶性给出。非零系数的位置跨度为 $3$，所以 $|h|>3$ 时 $\gamma_Y(h)=0$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3。** 两个输出都满足命题 2.2 的条件。对任意整数 $h$，先将 $Z$ 的系数代入式 (2.1)，再令 $u=q-j$、$v=q-k$：
$$
\begin{aligned}
\gamma_Z(h)
&=\sum_{j,k=0}^q a_{q-j}a_{q-k}\,\gamma_X(h-j+k)\\
&=\sum_{u,v=0}^q a_u a_v\,\gamma_X(h+u-v).
\end{aligned}
$$
交换求和下标 $u,v$ 后，右端成为 $\sum_{u,v=0}^q a_u a_v\,\gamma_X(h-u+v)$，即 $\gamma_Y(h)$。

若输入为方差 $\sigma^2>0$ 的白噪声，按命题 2.5，
$$
\gamma_{YX}(h)=\sigma^2a_h,\qquad
\gamma_{ZX}(h)=\sigma^2a_{q-h},
$$
其中把区间 $0$ 到 $q$ 外的系数补成零。因为 $\sigma^2>0$，两函数相同当且仅当 $a_j=a_{q-j}$ 对每个 $j=0,\ldots,q$ 成立，也就是倒排没有改变系数列。若倒排确实改变了系数，只看输出的自协方差分辨不出这两组权重，但与白噪声输入的互协方差可以分辨。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4。** 由命题 2.2，$Y$ 零均值弱平稳；由命题 2.5，$\gamma_Y(0)=\sigma^2\sum_j a_j^2>0$。因此只需判断所有非零滞后的自协方差是否都为零。

若只有 $a_m\ne0$，则对 $h\ne0$，$k$ 与 $k+h$ 不可能同时等于 $m$，式 (2.3) 的每一项均为零。故 $Y$ 是白噪声，方差为 $a_m^2\sigma^2$。

若至少有两个非零系数，取最小的非零下标 $m$ 和最大的非零下标 $n$，则 $m<n$。在滞后 $n-m$ 上，只有 $k=m$ 能使 $k$ 与 $k+n-m$ 都落在 $m$ 到 $n$ 之间。由命题 2.5，
$$
\gamma_Y(n-m)=\sigma^2a_na_m\ne0.
$$
所以 $Y$ 不是白噪声。这证明了充要条件。

若系数之和还须为 $1$，唯一的非零系数就必须等于 $1$。此时 $Y_t=X_{t-m}$，只改变时间位置，输出方差仍为 $\sigma^2$，不能严格降低。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5。** 命题 2.2 给出输出的零均值弱平稳性，以及
$$
\gamma_Y(h)=(1+c^2)\gamma_X(h)
-c\bigl(\gamma_X(h-1)+\gamma_X(h+1)\bigr).
$$
在 $h=0$ 时，
$$
\gamma_Y(0)=1+c^2-2cr=(c-r)^2+1-r^2>0,
$$
所以对任何实数 $c$，输出都有正的有限方差。对 $h\ge1$，三个输入滞后 $h,h-1,h+1$ 都非负，故
$$
\begin{aligned}
\gamma_Y(h)
&=r^{h-1}\bigl((1+c^2)r-c(1+r^2)\bigr)\\
&=r^{h-1}(r-c)(1-rc).
\end{aligned}
$$
若 $Y$ 是白噪声，取 $h=1$ 就得到 $(r-c)(1-rc)=0$，即 $c=r$ 或 $c=1/r$。反过来，任取这两个值之一，上式在所有正滞后上都为零；由自协方差的偶性，负滞后上的值也都为零。因此这两个值都使输出成为白噪声，并且没有其他解。将它们分别代入 $\gamma_Y(0)$，所得方差为
$$
1-r^2\quad(c=r),\qquad
\frac{1-r^2}{r^2}\quad(c=1/r).
$$

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 的解答。** 由命题 3.3，$\gamma(2)=a^2\gamma(0)$，所以 $a^2=1/9$，即 $a=1/3$ 或 $a=-1/3$。再由 $\gamma(0)=\sigma^2/(1-a^2)$ 得 $\sigma^2=9(1-1/9)=8$。这两组参数都满足命题 3.2 的条件，取方差为 $8$ 的白噪声即可分别构造对应的平稳解。

对任意整数 $k$，$\gamma(2k)=9(a^2)^{|k|}$，所以所有偶数时距的协方差都只取决于 $a^2$，无法辨别符号。若 $\gamma(3)=9a^3<0$，则 $a=-1/3$，故 $\gamma(1)=9a=-3$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 的解答。** 沿用命题 3.2 中的 $S_{t,m}$，记 $R=X_t^*-S_{t,m}$。$R$ 是 $\sum_{j=m}^{n-1}a^j\varepsilon_{t-j}$ 的均方极限。这个有限尾和与 $S_{t,m}-T$ 没有共同的输入时刻，按第 2.4 节的白噪声配对规则，两者乘积的期望为零。用第 3.2 节的均方极限配对不等式令 $n\to\infty$，便得 $\mathbb E[R(S_{t,m}-T)]=0$。

于是，利用命题 3.2 证明中的截断误差等式，以及最近 $m$ 项输入彼此不相关，得到
$$
\begin{aligned}
\mathbb E|X_t^*-T|^2
&=\mathbb E|R|^2+\mathbb E|S_{t,m}-T|^2\\
&=\frac{\sigma^2|a|^{2m}}{1-a^2}
  +\sigma^2\sum_{j=0}^{m-1}(a^j-b_j)^2.
\end{aligned}
$$
因为 $\sigma^2>0$，第二项恰在每个 $b_j=a^j$ 时为零。这给出唯一的最优权重，最小值就是第一项。

代入给定数值，$\sigma^2/(1-a^2)=1$，所以最小均方根误差为 $(3/4)^m$。它随 $m$ 严格递减，且 $(3/4)^4=81/256>1/4$，$(3/4)^5=243/1024<1/4$。因此至少保留 $5$ 项。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 的解答。** 记 $m_0=\mathbb E Y_0$、$V_0=\operatorname{Var}(Y_0)$、$v=\sigma^2/(1-a^2)$。将式 (3.2) 展开到时刻 $0$，对 $t\ge 0$ 有
$$
Y_t=a^tY_0+\sum_{j=0}^{t-1}a^j\varepsilon_{t-j}.
$$
当 $t=0$ 时和式为空。白噪声均值为零，所以 $\mathbb E Y_t=a^tm_0$。由题设，初值与和式不相关；和式内的输入异时刻不相关。因此
$$
\operatorname{Var}(Y_t)
=a^{2t}V_0+\sigma^2\sum_{j=0}^{t-1}a^{2j}
=v+a^{2t}(V_0-v).
$$
对于 $s>t$，$\varepsilon_s$ 与展开式里的 $Y_0$ 及每个输入都不相关，故与 $Y_t$ 不相关。对 $h\ge 1$，再用式 (3.2) 从 $t+h$ 展开到 $t$，新到的输入与 $Y_t$ 的协方差全为零，于是
$$
\operatorname{Cov}(Y_{t+h},Y_t)
=a^h\bigl[v+a^{2t}(V_0-v)\bigr].
$$
$h=0$ 时这就是上面的方差公式。

若序列二阶平稳，比较时刻 $0$ 和 $1$ 的均值及方差，得 $m_0=am_0$、$V_0=a^2V_0+\sigma^2$。因 $|a|<1$，这迫使 $m_0=0$、$V_0=v$。反过来，若这两个条件满足，上面的均值恒为零，协方差为 $a^hv$，只依赖时距。交换读数的次序也不改变协方差，故所有指标非负的读数对都满足平稳条件。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 的解答。** 由白噪声的均值和方差，$\mathbb E Y_0=0$，$\operatorname{Var}(Y_0)=(5/4)^2\cdot16=25$。命题 3.2 给出的平稳均值也是零，平稳方差为 $16/(1-9/25)=25$。

但 $\operatorname{Cov}(Y_0,\varepsilon_1)=(5/4)\cdot16=20$。对 $s\ge 2$，则有 $\operatorname{Cov}(Y_0,\varepsilon_s)=0$。由式 (3.2)，$Y_t=a^tY_0+\sum_{j=0}^{t-1}a^j\varepsilon_{t-j}$。和式中只有 $\varepsilon_1$ 与初值有非零协方差，它的权重为 $a^{t-1}$。故对 $t\ge 1$，
$$
\begin{aligned}
\operatorname{Var}(Y_t)
&=25a^{2t}+16\sum_{j=0}^{t-1}a^{2j}
  +2a^t a^{t-1}\cdot20\\
&=25+40a^{2t-1}.
\end{aligned}
$$
多出来的是初值与 $\varepsilon_1$ 的交叉项。它使 $\operatorname{Var}(Y_1)=49$，不同于 $\operatorname{Var}(Y_0)=25$，所以序列不平稳。

由命题 3.3，$\varepsilon_1$ 与 $X_0^*$ 不相关，因而 $Y_0$ 与 $X_0^*$ 也不相关。二者均值为零，各有方差 $25$，所以 $\|Y_0-X_0^*\|_2=\sqrt{50}$。命题 3.5 不要求初值与输入不相关，故对 $t\ge 0$ 可直接得到
$$
\|Y_t-X_t^*\|_2=5\sqrt{2}\,(3/5)^t.
$$

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 的解答。** 记 $W_{t,m}=-\sum_{j=1}^{m}a^{-j}\varepsilon_{t+j}$。对 $n>m$，第 2.4 节的配对规则给出
$$
\|W_{t,n}-W_{t,m}\|_2^2
=\sigma^2\sum_{j=m+1}^{n}|a|^{-2j}.
$$
因 $|a|^{-2}<1$，这一上界可用趋于零的几何级数尾和控制。由第 3.2 节所述的 $L^2$ 完备性，$W_{t,m}$ 收敛到 $W_t$。有限和的均值为零，平方范数为 $\sigma^2\sum_{j=1}^m |a|^{-2j}$，所以极限均值为零，方差为 $\sigma^2/(a^2-1)$。

对 $m\ge 2$，将指标移一位可得 $aW_{t-1,m}+\varepsilon_t=W_{t,m-1}$：左边的 $\varepsilon_t$ 正好抵消 $aW_{t-1,m}$ 的第一项。取均方极限便验证了递推。对整数 $h\ge 1$，把 $W_t$ 的前 $h$ 项与其余项分开，有
$$
W_t=-\sum_{j=1}^{h}a^{-j}\varepsilon_{t+j}+a^{-h}W_{t+h}.
$$
有限和中的输入时刻不晚于 $t+h$，而构成 $W_{t+h}$ 的输入时刻都晚于 $t+h$。先与 $W_{t+h,m}$ 配对，再取均方极限，便知这个有限和与 $W_{t+h}$ 不相关。因此
$$
\operatorname{Cov}(W_{t+h},W_t)
=\frac{\sigma^2}{a^2-1}a^{-|h|}.
$$
这里 $h=0$ 用方差公式，$h<0$ 用协方差的对称性。均值恒为零，协方差只依赖时距，所以 $W$ 二阶平稳。

最后，取一步拆分得 $W_{t-1}=-a^{-1}\varepsilon_t+a^{-1}W_t$。$\varepsilon_t$ 与 $W_t$ 不相关，因为后者只由更晚的输入构成，同样可先对有限和配对再取极限。于是
$$
\operatorname{Cov}(\varepsilon_t,W_{t-1})=-a^{-1}\sigma^2\ne 0.
$$
白噪声自身的异时刻不相关，并没有使本期输入与这个解的上一期状态不相关。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 记 $a=\gamma(0)$、$b=\gamma(1)$。由式 (4.1)，相邻两期的方差都等于 $a$，协方差为 $b$，故
$$
U=2a+2b,\qquad V=2a-2b.
$$
反解得 $a=(U+V)/4$、$b=(U-V)/4$。因为 $U,V$ 为正，$a>0$。由命题 4.2，所求充要条件为
$$
2|U-V|\le U+V,
$$
也就是 $1/3\le U/V\le3$。充分性来自命题 4.2 对这组 $a,b$ 的构造，再代回上面的和、差方差式即可得到原来的 $U,V$。

当 $U=26$、$V=14$ 时，$a=10$、$b=3$。命题 4.2 给出 $v_\pm=(10\pm\sqrt{100-36})/2$，即 $9$ 和 $1$。故参数对是 $(1/3,9)$ 与 $(3,1)$。按定义 4.4，只有 $(1/3,9)$ 严格可逆。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 对 $s\in\{1,-1\}$ 和整数 $n\ge1$，令 $T_n=\sum_{t=1}^n s^{t-1}Z_t$。方差展开式中，对角项一共是 $na$。非对角项只有相邻时点的协方差可能非零；相邻权重的乘积是 $s$，每对相邻时点在展开中出现两次。因此
$$
\operatorname{Var}(T_n)=na+2(n-1)sb.
$$
若 $b>0$，取 $s=-1$；若 $b\le0$，取 $s=1$。这样 $sb=-|b|$，于是对所有 $n\ge1$，
$$
0\le\frac{\operatorname{Var}(T_n)}n
=a-2\left(1-\frac1n\right)|b|.
$$
令 $n$ 趋于无穷，得到 $a\ge2|b|$，全程没有用到 MA 表示。

对 $a=1$、$b=3/5$，交错和的方差按给定记录算得
$$
n-2(n-1)\frac35=\frac{6-n}{5}.
$$
它在 $n=6$ 时等于零，在 $n=7$ 时第一次为负。所以七项交错和已足以否定这份记录。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 由 $X_{t+1}=\varepsilon_{t+1}+\theta\varepsilon_t$，令 $r=-1/\theta$，则
$$
\varepsilon_t=\theta^{-1}X_{t+1}+r\varepsilon_{t+1}.
$$
对右端的扰动反复使用同一关系，每次把时点向后移一期。代入 $m$ 次后得到
$$
\varepsilon_t=\theta^{-1}\sum_{j=1}^m r^{j-1}X_{t+j}+r^m\varepsilon_{t+m}.
$$
取和式为估计量，最后一项就是未被还原的部分。因为 $\operatorname{Var}(\varepsilon_{t+m})=v$ 且均值为零，均方误差为 $v|r|^{2m}=v|\theta|^{-2m}$，当 $m$ 趋于无穷时趋于零。命题 4.5 只准使用当期及过去的观测，而这里每项都是未来观测，所以两个结论不矛盾。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 由式 (4.3)，
$$
A_{t,m}-\varepsilon_t
=-\frac1{m+1}\sum_{k=0}^m(-\theta)^{k+1}\varepsilon_{t-k-1}.
$$
右边各扰动对应不同时点，均值为零且互不相关。由于 $|\theta|=1$，每个系数的平方都是 $1/(m+1)^2$，所以
$$
\mathbb E[(A_{t,m}-\varepsilon_t)^2]=\frac{(m+1)v}{(m+1)^2}=\frac v{m+1}.
$$
对 $0\le j\le m$，$X_{t-j}$ 出现在 $S_{t,j},S_{t,j+1},\ldots,S_{t,m}$ 中，每次的系数都是 $(-\theta)^j$，故它在 $A_{t,m}$ 中的系数为
$$
\frac{m-j+1}{m+1}(-\theta)^j.
$$
对 $j\ge1$，这个系数会随窗口长度 $m+1$ 改变。因此这里是用一系列不同的权重来逼近，不是命题 4.5 所要求的对同一列系数逐次截断。根仍在单位圆上，按定义 4.4，这套表示并不严格可逆。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 由两点分布算得 $\mathbb E\xi_t=0$、$\mathbb E\xi_t^2=2$、$\mathbb E\xi_t^3=2$。$X$ 的参数对为 $(2,2)$；对 $Y$，把 $2\xi_t$ 当作驱动噪声，则上一期噪声的系数为 $1/2$，噪声方差为 $8$，参数对是 $(1/2,8)$。两套噪声都满足定义 4.1，参数对经式 (4.2) 互换，故由命题 4.2 有相同的自协方差。又因为 $\xi_t$ 和 $\xi_{t-1}$ 独立同分布，交换它们不改变这对变量的联合分布。因此 $X_t=\xi_t+2\xi_{t-1}$ 与 $Y_t=2\xi_t+\xi_{t-1}$ 同分布。

比较相邻两期时，$\xi_{t+1}$ 独立于 $(\xi_t,\xi_{t-1})$ 且均值为零，所以含 $\xi_{t+1}$ 的项在以下期望中都消失。展开剩余的平方后，含有 $\xi_t$ 和 $\xi_{t-1}$ 的混合项也分别含有一个均值为零的一次因子，因独立性而消失。于是
$$
\begin{aligned}
\mathbb E[X_t^2 X_{t+1}]
&=2\,\mathbb E[(\xi_t+2\xi_{t-1})^2\xi_t]
=2\,\mathbb E\xi_t^3=4,\\
\mathbb E[Y_t^2 Y_{t+1}]
&=\mathbb E[(2\xi_t+\xi_{t-1})^2\xi_t]
=4\,\mathbb E\xi_t^3=8.
\end{aligned}
$$
两对观测都是有界的。若它们的联合分布相同，这两个混合矩就必须相等。因此，它们虽有相同的单期分布和自协方差，相邻两期的联合分布却不同。

</div>


## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解答。** 由定理 5.3，$Y$ 的谱密度是
$$
p_Y(\theta)=\frac{v}{M^2}\left|\sum_{j=0}^{M-1}e^{-ij\theta}\right|^2
=\frac vM K_M(\theta).
$$
若 $\theta$ 不是 $0$（模 $2\pi$），几何和的分母不为零，故密度为零当且仅当 $\theta=2\pi j/M$（模 $2\pi$），其中 $j=1,\ldots,M-1$。在原点和式为 $M$，所以 $p_Y(0)=v$，不是零点。由 $K_M$ 的系数或两窗口共有的噪声数目，
$$
\gamma_Y(k)=\frac v{M^2}\max\{M-|k|,0\}.
$$
方差为 $\gamma_Y(0)=v/M$，即密度对 $m$ 的积分，不是密度在原点的值。几项接近的平均减小了总方差，但没有把零频的增益减小。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解答。** 当 $k=0$ 时，$\gamma(0)=\pi/(2\pi)=1/2$。当 $k\ne0$ 时，
$$
\gamma(k)=\frac{1}{2\pi}\int_{-\pi/2}^{\pi/2}e^{ik\theta}\,d\theta
=\frac{\sin(k\pi/2)}{\pi k}.
$$
偶数阶（除零阶）为零；正奇数阶的绝对值为 $1/(\pi k)$。这些正奇数阶之和发散，因为 $1/(2j+1)\ge1/[2(j+1)]$ 对 $j\ge0$ 成立。另一方面，$pm$ 有限、非负、对称；定理 5.1 的正向积分计算保证它的整数矩正半定。可取 $\Theta$ 按 $2pm$ 分布、$U$ 为独立均匀相位，并令 $X_t=\cos(t\Theta+U)$，便由定理后的构造得到这些自协方差。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解答。** 各组成量互不相关的那些交叉项为零。振荡部分的协方差为
$$
\tau^2\big(\cos(\omega t)\cos(\omega(t+k))+\sin(\omega t)\sin(\omega(t+k))\big)
=\tau^2\cos(k\omega).
$$
加上随机常数和白噪声部分，得到 $\gamma(k)=\tau_0^2+\tau^2\cos(k\omega)+v\mathbf 1_{\{k=0\}}$。从整数矩逐项对照式（5.2），
$$
\nu_X=\tau_0^2\delta_0+\frac{\tau^2}{2}(\delta_\omega+\delta_{-\omega})+v m.
$$
季节差分的乘子为 $1-e^{-is\theta}$，模平方为 $2-2\cos(s\theta)$。它在零频为零，故随机常数永远被去掉；差分后的谱为
$$
\nu_Y=v(2-2\cos(s\theta))m
+\frac{\tau^2}{2}(2-2\cos(s\omega))(\delta_\omega+\delta_{-\omega}).
$$
若 $\tau>0$，两处原子同时消失，当且仅当 $s\omega\in2\pi\mathbb Z$。这是频率和差分间隔配合的结果，不是“所有振荡都能被差分去掉”。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解答。** 取 $n=K+1$ 和 $0<\eta<1$，令 $p_\pm(\theta)=1\pm\eta\cos(n\theta)$。两者都光滑、偶且处处至少为 $1-\eta>0$。写 $\cos(n\theta)=(e^{in\theta}+e^{-in\theta})/2$，正交积分给出
$$
\gamma_\pm(k)=\mathbf 1_{\{k=0\}}\ \pm\ \tfrac{\eta}{2}\mathbf 1_{\{|k|=n\}}.
$$
所以 $|k|\le K$ 内两套相同，在 $k=n$ 处不同。由定理 5.1 后的构造，两个谱都能由实值弱平稳序列实现；而它们在 $k=n$ 的矩不同，故谱测度不同。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解答。** 令 $B_N(\theta)=N^{-1}\sum_{t=1}^N e^{it\theta}$，满足 $|B_N(\theta)|\le1$，并且 $B_N(0)=1$。当 $\theta\ne0$（模 $2\pi$）时，有限几何和的绝对值至多为 $2/|1-e^{i\theta}|$，因此 $B_N(\theta)\to0$。由控制收敛定理，$B_N\to\mathbf 1_{\{0\}}$ 在 $L^2(\nu)$ 中成立。对任意两个样本长度，把谱表示代入有限线性组合的方差，得
$$
\|\overline X_M-\overline X_N\|_2^2=\int_{\mathbb T}|B_M-B_N|^2\,d\nu.
$$
所以 $\overline X_N$ 在 $L^2$ 中 Cauchy，收敛到一个均值为零的随机变量。其方差为 $\lim_N\|\overline X_N\|_2^2=\lim_N\int|B_N|^2\,d\nu=\nu(\{0\})$。极限在均方意义下为零，当且仅当零频处没有原子。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解答。** 将级数从第 $h$ 项切开，得到
$$
X_{t+h}=\phi^h X_t+\sum_{j=0}^{h-1}\phi^j\varepsilon_{t+h-j}.
$$
和式中的噪声全在 $t$ 之后。对每个 $s\le t$，其 $X_s$ 是 $s$ 及以前噪声线性组合的均方极限；白噪声的正交性说明上述和式垂直于每个 $X_s$，也垂直于闭空间 $M_t$。而 $\phi^h X_t$ 本身属于单个 $X_t$ 张成的空间。因此它既是使用全部过去的投影，也是只使用 $X_t$ 的投影。各期噪声正交，误差方差为
$$
v\sum_{j=0}^{h-1}\phi^{2j}=v\,\frac{1-\phi^{2h}}{1-\phi^2}.
$$
当 $\phi=0$ 时，这给出零预测与方差 $v$，同样成立。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解答。** 由式（4.1），只有零阶和一阶协方差可能非零，且 $a>0$、$|b|\le a/2$。只用 $X_{t-1}$ 时，正规方程是 $a b_1=b$，给出系数 $b/a$、误差方差 $a-b^2/a$。用两期时，
$$
\begin{pmatrix}a&b\\ b&a\end{pmatrix}
\begin{pmatrix}b_1\\b_2\end{pmatrix}
=\begin{pmatrix}b\\0\end{pmatrix}.
$$
由于 $a^2-b^2>0$，解为 $b_1=ab/(a^2-b^2)$、$b_2=-b^2/(a^2-b^2)$，误差方差为 $a-ab^2/(a^2-b^2)$。因此减少量为
$$
\frac{ab^2}{a^2-b^2}-\frac{b^2}{a}
=\frac{b^4}{a(a^2-b^2)}.
$$
它在 $b\ne0$、也就是 $\theta\ne0$ 时严格为正。尽管 $X_t$ 与 $X_{t-2}$ 的协方差为零，$X_{t-2}$ 仍能帮助分离 $X_{t-1}$ 中来自更早一期的部分。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解答。** 三角恒等式给出 $\gamma(k)=\tau^2\cos(k\omega)$，故一期的最优系数为 $\cos\omega$，误差方差为 $\tau^2(1-\cos^2\omega)=\tau^2\sin^2\omega>0$。另一方面，正弦和余弦序列都满足二阶递推
$$
X_t=2\cos(\omega) X_{t-1}-X_{t-2},
$$
所以两期能无误差预测，使用全部过去的误差也为零。$G_p$ 是 $p$ 个二维向量 $\tau(\cos((t-j)\omega),\sin((t-j)\omega))$ 的 Gram 矩阵，$1\le j\le p$。相邻两个向量不共线，因为夹角的正弦绝对值是 $\sin\omega>0$；因此 $G_1$ 秩为 $1$，其余 $G_p$ 秩为 $2$。由式（6.1），创新全为零，定理 6.4 中 $D_t=X_t$。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解答。** $\xi$ 的一阶与三阶矩为零、二阶矩为 $1$、四阶矩为 $2$。记 $W_t=\xi_t^2-1$，则 $W_t$ 是均匀随机符号，均值为零、方差为 $1$，且 $\mathbb E[\xi_t W_t]=0$。$X_t=\xi_t+W_{t-1}$ 的两项独立，故均值零、方差 $2$。相隔至少两期的 $X$ 由不相交的 $\xi$ 组生成，彼此独立；相邻的一对只有一项共享下标，其协方差是 $\mathbb E[\xi_{t-1}W_{t-1}]=0$。于是 $X$ 是白噪声，预测空间内的每个变量都和 $X_t$ 正交，线性预测为零且误差方差为 $2$。

令 $Y=X_{t-1}^2-2$，它的均值为零。展开 $X_{t-1}^2=(\xi_{t-1}+W_{t-2})^2$，用独立性和零均值，得
$$
\mathbb E[X_tY]=\mathbb E[W_{t-1}\xi_{t-1}^2]=2-1=1.
$$
同样展开四次方得 $\mathbb E X_{t-1}^4=2+6\cdot 1\cdot 1+1=9$，故 $\mathbb E Y^2=9-4=5$。预测为 $cY$ 时，均方误差是 $2-2c+5c^2$，在 $c=1/5$ 取最小值 $9/5$，严格小于 $2$。过去的某个平方值能帮助预测，虽说全部过去的任何线性组合都无能为力。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解答。** 以 $\omega$ 为频率角。$X$ 的谱密度由定理 5.3 给出，为 $v|1+\theta e^{-i\omega}|^2$。$u$ 的权重绝对可和，其乘子是 $(1+\theta^{-1}e^{-i\omega})^{-1}$。由于 $\theta$ 实且 $|\theta|>1$，分母无零点，且
$$
|1+\theta e^{-i\omega}|^2
=1+\theta^2+2\theta\cos\omega
=\theta^2|1+\theta^{-1}e^{-i\omega}|^2.
$$
因此 $u$ 的密度为 $\theta^2v$，即 $u$ 是方差 $\theta^2v$ 的白噪声。由级数相消（或先做有限和、再取 $L^2$ 极限），$X_t=u_t+\theta^{-1}u_{t-1}$。从定义级数，每个 $u_s$ 都属于 $M_s$。由这个反向公式，任意 $X_s$ 都是当期与前期 $u$ 的线性组合。因此对每个 $t$，截至 $t$ 的 $u$ 与 $X$ 的闭线性张成空间相同。

白噪声 $u_t$ 垂直于截至 $t-1$ 的 $u$ 的闭张成空间，也就是 $M_{t-1}$；同时 $\theta^{-1}u_{t-1}\in M_{t-1}$。故 $e_t=u_t$。由式（6.2）或正交分解，$\psi_0=1,\ \psi_1=\theta^{-1},\ \psi_j=0$（$j\ge2$），且 $D_t=0$。原配方的噪声方差为 $v$，实际一步创新方差却是 $\theta^2v$；这两个量在 $|\theta|>1$ 时不同。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解答。** 当期单位扰动先给 $\psi_0=1$，下一期同时有直接残留和读数递推，给 $\psi_1=\theta+\phi=-1/4$；再往后的递推每期只乘 $-1/2$。所以 $\psi_2=1/8,\ \psi_3=-1/16,\ \psi_4=1/32$。按式（7.3），
$$
\gamma(0)=3\left(1+\frac{1/16}{3/4}\right)=\frac{13}{4},\qquad
\gamma(1)=3\left(-\frac14-\frac{1/32}{3/4}\right)=-\frac78.
$$
再由 $\gamma(k)=\phi\gamma(k-1)$（$k\ge2$），得到 $\gamma(2)=7/16,\ \gamma(3)=-7/32$。读数传递的负系数让影响随时间变小，同时逐期换符号。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解答。** 滞后的比值给出 $\phi=(-5/12)/(-5/4)=1/3$。对残留序列 $U_t=X_t-X_{t-1}/3$，展开方差和协方差得
$$
a=\frac{10}{9}\frac{33}{4}-\frac23\left(-\frac54\right)=10,\qquad
b=\frac{10}{9}\left(-\frac54\right)-\frac13\left(\frac{33}{4}-\frac{5}{12}\right)=-4.
$$
方差根是 $(10\pm6)/2$，分别为 $8$、$2$。取 $8$ 得 $\theta=-1/2$，取 $2$ 则 $\theta=-2$，违反严格可逆。用 $c=-1/6$ 代回：$\gamma(0)=8(1+1/32)=33/4$，$\gamma(1)=8(-1/6+1/96)=-5/4$，$\gamma(2)=\gamma(1)/3=-5/12$，继而 $\gamma(3)=-5/36$。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解答。** 若 $\theta=-\phi$，把 $X=\varepsilon$ 代入递推，两边相同；在 $|\phi|<1$ 的范围内命题 7.1 又保证该解唯一。因此每个 $(\phi,-\phi,2)$（$|\phi|<1$）都生成同一条驱动过程。反过来，即使只要求自协方差相同，也有 $\gamma(1)=0$。式（7.3）中 $v>0$ 且 $1+\phi\theta>0$，所以一定有 $\theta=-\phi$，随之 $\gamma(0)=v$。要求方差相同就必须取 $v=2$。冗余的是一对相消的系数，不是噪声尺度。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解答。** 在第 $t+1$ 期解出 $X_t=2^{-1}(X_{t+1}-\varepsilon_{t+1})$，连续代入得到
$$
X_t=2^{-n}X_{t+n}-\sum_{j=1}^n2^{-j}\varepsilon_{t+j}.
$$
均方有界使第一项趋于零；因为 $\sum_{j\ge1}4^{-j}=1/3$，有限噪声和有 $L^2$ 极限。故唯一可能的解是 $-\sum_{j\ge1}2^{-j}\varepsilon_{t+j}$，反代验证它确实满足递推。系数不随 $t$ 变、噪声正交，使均值零且协方差仅依赖时差，方差是 $v/3$。它与未来的 $\varepsilon_{t+1}$ 有协方差 $-v/2$；由白噪声的正交性，任何当期与过去噪声的均方极限线性组合都和 $\varepsilon_{t+1}$ 正交，因此不是因果解。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解答。** 一步预测为 $(1/2)2-(1/4)(-1)=5/4$，误差仅含 $\varepsilon_{t+1}$，方差是 $4$。往后再预测两步时，预测值只按系数 $1/2$ 逐期传递，故三步预测是 $5/16$。写出三步误差，
$$
X_{t+3}-P_{M_t}X_{t+3}
=\varepsilon_{t+3}+\frac14\varepsilon_{t+2}+\frac18\varepsilon_{t+1}.
$$
三项互不相关且权重不同，方差是 $4(1+1/16+1/64)=69/16$，而非 $3\cdot4$。两个较早的扰动在到达第 $t+3$ 期前只保留了部分影响。

</div>

<div data-mb-solution="ch07-ex06-answer" data-mb-for="ch07-ex06">

**练习 7.6 解答。** 分母的根为 $2,-4$，所以原方程的唯一平稳解因果。分子根是 $1/2$，按推论 7.8 反射后，分子为 $1-z/2$，方差改为 $4v$。它恰好与分母的同名因子约去，得到归一化的严格可逆配方
$$
(1+B/4)X_t=e_t,\qquad \operatorname{Var}(e_t)=4v .
$$
也可从原式直接写出 $e_t=(1+B/4)X_t=[(1-2B)/(1-B/2)]\varepsilon_t$。此滤波的圆周模长为 $2$，故 $e$ 的谱是常数 $4v$。它能由当期与过去的观测计算，$X$ 又可因果展开为 $e$ 的级数，故按定理 7.7，$e_t$ 是实际的一步线性创新；原驱动的方差是 $v$，与该创新不同。

向前迭代两步得到 $X_{t+2}=X_t/16-e_{t+1}/4+e_{t+2}$。后两项与截至 $t$ 的所有读数正交，所以最佳线性预测为 $X_t/16$，其误差方差为 $4v(1+1/16)=17v/4$。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解答。** 样本均值为 $4$，中心化序列为 $(-2,0,-1,3)$。零阶和为 $4+0+1+9=14$，一阶和为 $0+0-3=-3$，二阶和为 $2+0=2$，三阶和为 $-6$。四个和都除以 $4$，得到 $(7/2,-3/4,1/2,-3/2)$。于是
$$
\widehat\phi_4=\frac{-3/4}{7/2}=-\frac3{14},\qquad
\widehat v_4=\frac72-\frac{(-3/4)^2}{7/2}=\frac{187}{56}.
$$
最后两期的较大反向偏差拉低了相邻协方差。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解答。** 对 $Z_t=Y_tY_{t+1}$，$\mathbb E Z_t=0$，且独立性给出 $\mathbb E Z_t^2=v^2<\infty$。距离至少两期的 $Z_s,Z_t$ 独立。相邻两项虽共享一个读数，但
$$
\mathbb E[Z_tZ_{t+1}]=\mathbb E[Y_tY_{t+1}^2Y_{t+2}]
=\mathbb E Y_t\cdot v\cdot\mathbb E Y_{t+2}=0.
$$
因此 $\operatorname{Var}(G_n(1))=(n-1)v^2/n^2$。与此不同，$G_n(0)=n^{-1}\sum Y_t^2$ 有有限均值 $v$，但 $G_n(0)^2\ge n^{-2}Y_1^4$；若四阶矩无限，其第二矩就无限，方差也无限。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解答。** 按实际配对数除，三个值依次是 $6/3=2,\ (-4)/2=-2,\ 1/1=1$。写相应矩阵的二次型：对 $a=(1,2,1)^{\mathsf T}$，对角项为 $2(1^2+2^2+1^2)=12$，相邻项为 $2(-2)(1\cdot2+2\cdot1)=-16$，隔一项为 $2\cdot1(1\cdot1)=2$，相加得 $-2$。统一分母则改用 $(2,-4/3,1/3)$，该二次型为 $12-32/3+2/3=2$，与命题 8.1 相符。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解答。** 记 $Y_i=X_i-\mu$、$d_n=\overline X_n-\mu$。均有 $\mathbb E[Y_i d_n]=v/n$、$\mathbb E d_n^2=v/n$，所以
$$
\mathbb E[(Y_i-d_n)(Y_j-d_n)]=v\mathbf1_{\{i=j\}}-v/n.
$$
零阶有 $n$ 个同下标项，故 $\mathbb E\widehat\gamma_n(0)=(1-1/n)v$；滞后 $k\ge1$ 有 $n-k$ 个不同下标项，故 $\mathbb E\widehat\gamma_n(k)=-(n-k)v/n^2$。即使真正互不相关，减去共同估出来的均值也使各对乘积的期望略偏向负值。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解答。** 总体均值为零、总体自协方差为 $\tau^2+v\mathbf1_{\{k=0\}}$，因为 $S$ 从每一期共享，而不同时点的噪声独立且均值零。样本中心化恰好抵消了 $S$：
$$
X_t-\overline X_n=\varepsilon_t-\overline\varepsilon_n.
$$
由定理 8.3，$\widehat\gamma_n(k)$ 的概率极限为 $v\mathbf1_{\{k=0\}}$，漏掉了 $\tau^2$。已知均值的统计量则等于
$$
(1-k/n)S^2
 +\frac{S}{n}\sum_{t=1}^{n-k}(\varepsilon_t+\varepsilon_{t+k})
 +\frac1n\sum_{t=1}^{n-k}\varepsilon_t\varepsilon_{t+k}.
$$
中间项的 $L^2$ 范数至多为 $2\tau\sqrt{v/n}$：用 $S$ 与噪声的独立性，以及两个噪声和各自的均方范数即可。最后一项由定理 8.3 收敛到 $v\mathbf1_{\{k=0\}}$。因此 $G_n(k)$ 的概率极限为 $S^2+v\mathbf1_{\{k=0\}}$，由于 $S^2$ 不为常量，这不是总体协方差。每条路径只取到一个 $S$，加长这一条路径不会生成关于其他 $S$ 的观测。

</div>


## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解答。** 令 $\omega=0$，所有复指数都等于一，故
$$
I_n(0)=\frac1n\left(\sum_{t=0}^{n-1}X_t\right)^2=n\overline X^2.
$$
对中心化数据，和是零，所以相应零频读数恒为零。对均值已知为零的高斯白噪声，$\sum_t X_t/(\sigma\sqrt n)$ 是标准正态，平方即给 $I_n(0)/\sigma^2\sim\chi^2_1$。把零频设成零并不是从数据看出了真实谱为零，而是减去样本均值后的恒等式。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解答。** 内部正频的下标是 $k=1,2,3$；特殊实频为 $k=0,4$。常数向量和交替符号向量正交，也与三个内部格点的正余弦向量正交，这是定理 9.4 所用有限等比和在 $n=8$ 的特例。因此这五个读数独立；内部格点除以 $\sigma^2$ 后是指数分布，两个特殊读数对应卡方。$k=7$ 与 $k=1$ 共轭，所以它们的周期图读数逐样本相同。二者的平均恰等于原读数，方差仍为 $\sigma^4$。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解答。** 零角度时定义式中的和为 $n$，故 $K_n(0)=n$。对 $\ell=1,\ldots,n-1$，$q=e^{2\pi i\ell/n}$ 满足 $q^n=1$、$q\ne1$，所以 $\sum_{t=0}^{n-1}q^t=(1-q^n)/(1-q)=0$，平方后得到所需零点。一个恰好落在格点的单原子，对其余格点的核贡献确实为零；对于实余弦，要同时计入另一侧的共轭原子（其本所在格点不是泄漏）。核在格点之间一般不为零，而未对齐的其他谱线也不具有上述整组零点，因而不能据此说连续频率图上没有泄漏。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解答。** 零阶平方和是 $1+4+1=6$；一阶乘积和是 $1\cdot2+2\cdot1+1\cdot0=4$；二阶为 $1\cdot1+2\cdot0=1$；三阶为 $1\cdot0=0$。都除以四，得到 $G_4(0)=3/2,\ G_4(1)=1,\ G_4(2)=1/4,\ G_4(3)=0$。由 (9.1)，积分取零阶系数，即 $3/2$；代入 $\omega=\pi$ 则是 $3/2-2+1/2=0$。也可直接看交替符号和 $1-2+1-0$ 为零。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解答。** 把 $\omega=\omega_0$ 代入例题 9.3 的结果，得
$$
\mathbb E I_n(\omega_0)=\frac{A^2n}{4}+\frac{A^2}{4}K_n(2\omega_0).
$$
因为 $\sin\omega_0\ne0$，第二项介于零和 $A^2/(4n\sin^2\omega_0)$ 之间。峰随记录增长而变高，但单核的总质量仍是一。这条谱是两个点质量，在 $A\ne0$ 时不能写成 $f\,dm$，更没有连续密度，因此没有触犯一致收敛的假设。$A=0$ 时过程恒为零，等式也仍成立。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 解答。** 三角窗权重在 $h=0,1,2$ 处分别为 $1,2/3,1/3$。合并正负次项后，
$$
K_3(u)=1+\frac43\cos u+\frac23\cos(2u),\qquad
\widehat f_{n,2}(\omega)=G_n(0)+\frac43G_n(1)\cos\omega+\frac23G_n(2)\cos(2\omega).
$$
单看三项可以有负贡献，但 $K_3$ 本身是一个模平方除以三，非负且积分为一，所以 $\widehat f_{n,2}(\omega)$ 是由非负权重给出的周期图平均，不会得到负值。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 解答。** $|h|\ge2$ 的总体协方差均为零，因此期望只留两项，
$$
\mathbb E\widehat f_{n,M}(\omega)
=\gamma(0)+2\left(1-\frac1{M+1}\right)\left(1-\frac1n\right)\gamma(1)\cos\omega.
$$
与 $f$ 相减，在 $\omega=0$ 或 $\pi$ 达到最大绝对值，即
$$
2|\gamma(1)|\left(\frac1{M+1}+\frac1n-\frac1{n(M+1)}\right).
$$
本例 $C_1=2|\gamma(1)|$，所以 (10.2) 只少写了两个三角衰减因子合并时的交乘修正，并非遗漏另一个滞后项。若 $\gamma(1)=0$，二者都给零偏差。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 解答。** 此时 $\Gamma=\sigma^2 I$，且 $A_{ij}=w_M(i-j)/n$。对角有 $n$ 个元素，每条滞后绝对值为 $h$ 的两条对角线共 $2(n-h)$ 个元素，故
$$
\operatorname{Var}(\widehat f_{n,M}(0))
=\frac{2\sigma^4}{n^2}\left[n+2\sum_{h=1}^M(n-h)\left(1-\frac h{M+1}\right)^2\right].
$$
$\sum_{h=1}^M(1-h/(M+1))^2=\sum_{j=1}^M j^2/(M+1)^2=M(2M+1)/(6(M+1))\sim M/3$；又 $1-M/n\le (n-h)/n\le1$，故可将和中的 $n-h$ 一致换成 $n$ 并只引入相对 $o(1)$。对角项相对 $nM$ 可忽略，于是当 $\sigma^2>0$ 时方差等价于 $4\sigma^4M/(3n)$；$\sigma^2=0$ 时恒为零。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 解答。** 按定理 9.4，各读数独立且同均值 $\sigma^2$、同方差 $\sigma^4$。平均值的期望是 $\sigma^2$，方差是 $\sigma^4/q$。每个共轭点只是原值的精确重复，因此取 $2q$ 项平均仍是同一随机变量，有效独立频点数仍为 $q$，不是 $2q$。特别地，频点间隔再小也不能把这对共轭点误算成额外信息。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 解答。** 当 $0<\alpha<1$ 时，$M+1\asymp n^\alpha$，(10.2) 给偏差平方 $O(n^{-2\alpha})$，(10.4) 给方差 $O(n^{\alpha-1})$。平衡指数 $-2\alpha=\alpha-1$ 得 $\alpha=1/3$，上界为 $O(n^{-2/3})$。但这是 $\sup_{\omega} \mathbb E|\widehat f_{n,M}(\omega)-f(\omega)|^2$ 的上界，不能把期望和上确界交换。比如非负随机量 $Y_j=\mathbf1_{\{U=j\}}$，其中 $U$ 在 $1,\ldots,n$ 上均匀，则 $\sup_j \mathbb E Y_j=1/n$，却有 $\mathbb E\sup_j Y_j=1$。谱估计若要改成后者，需另行控制不同频率上的共同波动。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 解答。** $D_3=0^2+1^2+3^2=10$，$\sum_{k=1}^3Y_kY_{k-1}=0+3+6=9$，故 $\widehat\rho_3=9/10$。增量为 $1,2,-1$；端点平方差为 $4$，增量平方和为 $6$，所以恒等式右侧为 $(4-6)/2=-1$。这也等于 $(9/10-1)\cdot10$。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 解答。** $\mathbb EY_{k-1}^2=(k-1)\sigma^2$，故分母标准化后的期望为
$\sum_{k=1}^n(k-1)/n^2=(n-1)/(2n)$。终值是 $n$ 个独立正态变量之和，$Y_n/(\sigma\sqrt n)$ 精确服从 $N(0,1)$。分母的极限 $I=\int_0^1 B(s)^2ds$ 确有期望 $1/2$，但它不是常数：高斯四阶矩给 $\operatorname{Cov}(B(s)^2,B(t)^2)=2\min(s,t)^2$，于是
$$
\operatorname{Var}(I)=4\int_0^1\int_0^t s^2\,ds\,dt=\tfrac13 .
$$
分子与分母来自同一条布朗路径；求联合极限后才能相除，不能把随机分母替成均值。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 解答。** 分母严格正，符号仅取决于 $B(1)^2-1$。设 $Z\sim N(0,1)$，正概率为
$\Pr(|Z|>1)=2[1-\Phi(1)]\approx0.3173$，取零的概率为零。标准正态大于零的概率是 $1/2$，故两者不可能同分布。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 解答。** 乘 $a$ 后斜率的分子和分母同乘 $a^2$，$\widehat\rho_n$ 不变。每个残差乘 $a$，因而 $\widehat\sigma_n$ 乘 $|a|$；$\sqrt{D_n}$ 也乘 $|a|$，所以 $T_n$ 不变。加入截距则先把回归两列各自减掉样本均值，拟合的向量空间变了；这不是给整个样本换一种计量单位。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 解答。** 写 $Y_k=\mu k+S_k$，$S_k=\sum_{j=1}^k\varepsilon_j$。强大数律给 $S_k/k\to0$ 几乎必然。对这样的路径，给定 $\eta>0$，足够大的 $k$ 有 $|S_k|\le\eta k$；有限初始项再除以 $n$ 可忽略，故 $\max_{k\le n}|S_k|/n\to0$。所以 $Y_n^2/n^2\to\mu^2$，而
$$
\frac{D_n}{n^3}=\frac1n\sum_{k=1}^n\left(\mu\frac{k-1}n+\frac{S_{k-1}}n\right)^2\to\frac{\mu^2}3 .
$$
另由强大数律，$n^{-1}\sum_k(\mu+\varepsilon_k)^2\to\mu^2+\sigma^2$，故增量平方和除以 $n^2$ 后趋零。端点恒等式给 $n(\widehat\rho_n-1)\to (\mu^2/2)/(\mu^2/3)=3/2$，上述收敛都几乎必然。漂移改变了整条路径的尺度，不是定理 11.1 的零漂移模型。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 解答。** 若 $c\ne0$，在三角形 $0\le r\le s\le t$ 上交换积分，得
$$
\int_0^t J_c(s)\,ds
=\int_0^t B(r)\left[1+c\int_r^t e^{c(s-r)}ds\right]dr
=\int_0^t e^{c(t-r)} B(r)\,dr .
$$
所以 $B(t)+c\int_0^tJ_c(s)ds$ 正是原定义的 $J_c(t)$。$c=0$ 时两边都只留下 $B(t)$，与第十一章的单位根路径相同。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 解答。** 令 $c=-1$，协方差为
$$
\operatorname{Cov}(J_{-1}(s),J_{-1}(t))
=e^{-(t-s)}\int_0^s e^{-2(s-r)}dr
=\frac{e^{-(t-s)}}2(1-e^{-2s}),\qquad s\le t.
$$
令 $s=t$ 得方差 $(1-e^{-2t})/2$。初值固定为零，早期方差尚未达到 $1/2$；平稳模型需要相应的随机初值，而不是这条从零开始的路径。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 解答。** 在同一创新下，两个归一化过程相差 $x(1+c/n)^{\lfloor nt\rfloor}$。当 $n$ 足够大底数为正，利用 $n\log(1+c/n)\to c$ 与 $|\lfloor nt\rfloor/n-t|\le1/n$ 可知这一差值一致趋于 $xe^{ct}$，所以新路径为 $J_c^x(t)=J_c(t)+xe^{ct}$。新归一化路径仍一致有界，故原证明的增量平方控制不变。端点恒等式中必须保留初值平方：
$$
n(\widehat\rho_n-1)\Rightarrow
\frac{J_c^x(1)^2-x^2-1}{2\int_0^1[J_c^x(s)]^2ds}.
$$
若 $x\ne0$，连续路径在零点处非零保证分母正；若 $x=0$，直接用定理 12.2。实际初值若为固定常数 $y$，只需以 $y/(\sigma\sqrt n)$ 替换 $x$；因 $\sup_{k\le n}|1+c/n|^k$ 一致有界，归一化初值的影响消失。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 解答。** 用 $\rho_n=1+c/n$ 得恒等式
$n(\widehat\rho_n-\rho_n)=n(\widehat\rho_n-1)-c$，故其极限为
$$
\frac{J_c(1)^2-1}{2I_c}-c .
$$
当 $c=0$ 时 $J_0=B$，退回定理 11.1。同一个 $c$ 下，两种中心的确只差常数；但不同 $c$ 改变了整个 $J_c$ 的协方差，因此这里不是拿同一个参考随机变量再平移。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 解答。** 展开递推并利用创新独立得
$\operatorname{Var}(Y_{n,n})/(\sigma^2n)=n^{-1}\sum_{j=0}^{n-1}\rho_n^{2j}$。固定系数 $0.8$ 时，该分子级数不超过 $1/(1-0.8^2)$，故极限为零。局部系数为 $1-1/n$ 时，几何和化为
$$
\frac{1-(1-1/n)^{2n}}{n[1-(1-1/n)^2]}
\longrightarrow\frac{1-e^{-2}}2 .
$$
它与练习 12.2 在 $t=1$ 的值一致；一条链的终点波动在 $\sqrt n$ 尺度上消失，而另一条不消失。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 解答。** 对称性给均值和三阶矩均为零。二阶矩为 $2(1/6)3=1$，四阶矩为 $2(1/6)9=3$，所以 $\kappa=3-3=0$。二次型的期望与方差因此与标准高斯一致，但在一维取矩阵 $(1)$ 即见分布不同：$\xi^2$ 在零点有质量 $2/3$、在 $3$ 有质量 $1/3$，标准高斯的平方为连续的 $\chi^2_1$。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 解答。** 权重为 $w_1(0)=1$、$w_1(1)=1/2$，即 $A$ 对角为 $1/2$，两个跨项为 $1/4$。等概率符号下，$\widehat f_{2,1}(0)=1+\xi_0\xi_1/2$，取 $1/2,3/2$ 各一半，方差 $1/4$。改为正态后，$\kappa=0$，方差 $2\|A\|_F^2=2(2/4+2/16)=5/4$。差恰为对角平方的波动贡献：符号扰动的平方恒为 $1$，而正态扰动的平方不恒定。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 解答。** $J=1+1/2=3/2$，$J_1=1/2$。由一次系数重叠得 $\gamma(\pm1)=1/2$，其余非零滞后无重叠，所以 $\sum_h|h||\gamma(h)|=1$。平方偏差和方差上界分别为 $O(M^{-2})$ 与 $O(M/n)$。若 $M=\lfloor n^{1/4}\rfloor$，两项为 $O(n^{-1/2})$ 和 $O(n^{-3/4})$，取较慢的 $O(n^{-1/2})$。若阶为 $n^{1/3}$，两项均为 $O(n^{-2/3})$。这是上界的比较，不是两组实测误差的精确等式。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 解答。** 化开 $\operatorname{Var}(\xi^\top (B+C)\xi)$ 后减去两个单独方差再除以 $2$，所得就是协方差。Frobenius 平方的交叉项为 $2\operatorname{tr}(BC)$（$B,C$ 对称），对角平方的交叉项为 $2\sum_sB_{ss}C_{ss}$，故结果为 $2\sigma^4\operatorname{tr}(BC)+\kappa\sum_sB_{ss}C_{ss}$。即使两个二次型使用互相正交的投影，第一项为零时，第二项也未必为零。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 解答。** 标准白噪声下，协方差项除零滞后外的期望均为零，而零滞后平均期望为 $1$，所以 $\mathbb E\widehat f_X(\omega)=\mathbb ER^2=5/2$，在每个频点无偏。$s\ne t$ 时，$\mathbb E X_s^2X_t^2=\mathbb ER^4=(1+16)/2=17/2$，减去 $(5/2)^2$ 得 $9/4$。这两次观测虽然在线性意义上不相关，平方却共享同一个振幅；长记录可以消去 $Z_t$ 自己的平方波动，但不能使一个已抽中的 $R^2$ 再平均成总体期望。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 解答。** $\Psi(\omega)=1+e^{-i\omega}/2$。对于有滞后的那项，换下标后窗口少 $n-1$、多 $-1$，故余项为
$$
\frac{e^{-i\omega}}{2\sqrt n}
\left(\xi_{-1}e^{i\omega}-\xi_{n-1}e^{-i(n-1)\omega}\right).
$$
两个扰动独立且均值零，模平方的期望为 $(1+1)/(4n)=1/(2n)$。$\omega$ 趋近 $\pi/2$ 时 $|\Psi|^2\to |1-i/2|^2=5/4$，读数的极限为 $(5/4)E$，其中 $E$ 为均值一的指数变量。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 解答。** $9=10-1$ 与 $1$ 重复，$6=10-4$ 与 $4$ 重复，因此四项平均等于两个不同读数的平均。若白噪声方差为 $\sigma^2$，这两个读数独立、各自方差 $\sigma^4$，故平均方差 $\sigma^4/2$，而不是 $\sigma^4/4$。格点 $0,5$ 分别是 $0,\pi$，它们只有实方向；读数除以 $\sigma^2$ 后各服从 $\chi_1^2$，而非均值一的指数分布。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 解答。** 当 $q=1$，Gamma 分布是率一的指数，分位数为 $a_1=-\log(0.975)$、$b_1=-\log(0.025)$。区间为 $[I_n/(-\log 0.025),\, I_n/(-\log 0.975)]$。对 $q=4$，极限相对读数 $\overline I_n/f(\omega_0)$ 是四个独立单位指数的平均，均值为 $1$、标准差为 $1/2$。这一极限本身不是常量，所以只增加 $n$ 而保持 $q=4$ 不会让相对读数渐近集中在 $1$；本题说的是极限分布的标准差，并未从分布收敛直接推出有限样本二阶矩收敛。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 解答。** 对格点 $k$ 写 $A_k(i,j)=\cos((i-j)\omega_k)/8$，则 $I_k=\xi^\top A_k\xi$。由内部格点的正余弦正交性，$A_1A_2=0$；每个对角元却都为 $1/8$。练习 13.4 用 $\kappa=-2$ 给协方差 $0-2\cdot 8/8^2=-1/4$，有限样本并不独立。对一般 $n$ 的不同内部格点，同样计算给 $-2/n$，会趋于零；定理 14.1 是分布上的渐近独立，不声称固定 $n$ 独立。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 解答。** 令 $\omega=2\pi/n$、$\Psi=1-e^{-i\omega}$。由练习 14.1 的换下标，利用 $e^{-in\omega}=1$ 得
$$
\sqrt n\,D_{X,n}=\sqrt n(1-e^{-i\omega})D_{\xi,n}-(\xi_{-1}-\xi_{n-1}).
$$
第一项的 $L^2$ 范数不超过 $\sqrt n\,|\omega|\sigma=2\pi\sigma/\sqrt n$，趋于零。第二项每个 $n$ 都与两份独立扰动之差同分布，故 $n I_n\to_d (\xi'-\xi'')^2$，其中 $\xi',\xi''$ 独立同分布且方差正，极限并非恒为零。另一方面 $nf(2\pi/n)=n\sigma^2|1-e^{-2\pi i/n}|^2\to0$。若 $I_n/f(2\pi/n)$ 收敛到单位指数，它必紧，乘趋零常数就会使 $nI_n$ 趋零，矛盾。这里极限是滤波边缘留下的扰动，不是内部正谱的指数尺度。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 解。** $\gamma(0)=5/4$，$\gamma(1)=\gamma(-1)=1/2$，其它项为零，故 $f(\omega)=5/4+\cos\omega$。窗估计的精确期望是 $5/4+(1-1/n)w(1/M)\cos\omega$，因此偏差是 $\bigl[(1-1/n)w(1/M)-1\bigr]\cos\omega$。因为 $M^2(w(1/M)-1)\to-\pi^2/4$ 且 $M^2/n\to0$，缩放偏差趋向 $-(\pi^2/4)\cos\omega$，等于 $(\pi^2/4)f''(\omega)$。在 $\omega=\pi/2$，这一模型的精确偏差就为零。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 解。** Bartlett 窗中央的权重差按 $|h|/M$ 增长，一阶绝对协方差矩可和便给偏差 $O(M^{-1}+n^{-1})$，平方后与 $M/n$ 配平得到 $M\asymp n^{1/3}$、均方上界 $O(n^{-2/3})$。Hann 窗中央的权重差按 $(h/M)^2$ 增长，二阶绝对协方差矩可和给偏差 $O(M^{-2}+n^{-1})$。此时配平 $M^{-4}$ 与 $M/n$，得 $M\asymp n^{1/5}$、上界 $O(n^{-4/5})$。两式都是在对应正则条件下的上界，不能仅由窗名推断任一序列实际达到这个阶。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 解。** $\widehat\gamma_n(h)=(-1)^h(1-|h|/n)$。窗权重 $w(1/3)=3/4,w(2/3)=1/4,w(1)=0$，而 $\cos(2\omega)=1/8$。因此估计是
$$
1-2(3/4)(1-1/n)(3/4)+2(1/4)(1-2/n)(1/8)
=-\frac1{16}+\frac1n.
$$
$n=16$ 时恰为零，第一个严格为负的整数样本长度是 $17$。这里原始数据为实值，故不是由复样本才出现的例外。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 解。** 当原估计 $a\ge0$，截断不改变它；当 $a<0$ 而真值 $f\ge0$，有 $|0-f|=f\le f-a=|a-f|$，逐点平方误差不增加。按 $d\omega/(2\pi)$ 积分，原窗估计只有零滞后项留下，平均是 $\widehat\gamma_n(0)$。截断后增加了原来负部绝对值的积分；如果原估计在某点严格为负，它作为有限三角多项式连续，在一个邻域内仍为负，所以积分严格增加。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 解。** 导数为 $-4a/M^5+b/n$，从负变正于 $M=(4an/b)^{1/5}$，是全局最小点。代入得最小上界 $5\cdot4^{-4/5}a^{1/5}b^{4/5}n^{-4/5}$。当 $a=0$ 时这个近似只剩随 $M$ 增长的方差项，找不到原来的内部平衡；实际最优要看剩下的偏差项和允许的带宽范围，不能把公式中的零带宽当作可用解。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**练习 16.1 解。** 对 Hann 窗，平方为 $(1+2\cos(\pi u)+\cos^2(\pi u))/4$；三项在 $[-1,1]$ 的积分分别为 $2,0,1$，故 $V_w=3/4$。三角窗的积分为 $2\int_0^1(1-u)^2\,du=2/3$。在同一窗口半宽 $M$ 下，Hann 窗的平方权重总量更大，故其内部频点的领先方差常数是 $3f(\omega)^2/4$ 而非 $2f(\omega)^2/3$。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**练习 16.2 解。** 白噪声有 $\Gamma_n=\sigma^2 I$，所以 $\operatorname{Var}(\widehat f)=2\sigma^4\|A_n\|_F^2$。$M=2$ 时，Hann 的一阶权重是 $1/2$、二阶权重为零，且 $\cos(\pi/3)=1/2$。于是
$$
n\operatorname{Var}(\widehat f_{n,2})
 =2\sigma^4\left[1+2(1-1/n)(1/2)^2(1/2)^2\right]
 =2\sigma^4\left[1+\frac{1-1/n}{8}\right].
$$
这是有限带宽的精确矩阵平方和，不要求令 $M$ 趋向无穷。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**练习 16.3 解。** 在零频，余弦平方恒为一，所以 $(n/M)\|A_n\|_F^2$ 的 Riemann 和直接趋向 $V_w$，没有内点频率的 $1/2$。协方差近似乘 $f(0)$ 的论证仍然适用，故方差常数为 $2f(0)^2V_w$。若 $f(0)>0$，光谱二次型在独立高斯平方项中的最大缩放系数仍趋零，因此同一 Lyapunov 论证给这个方差的正态极限，不须知道单个零频周期图的分布；若 $f(0)=0$，该尺度退化。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**练习 16.4 解。** 该模型 $f(\omega)=5/4+\cos\omega$，在 $\omega=\pi/3$ 有 $f=7/4$、$f''=-1/2$。Hann 的 $\kappa=\pi^2/4,V_w=3/4$，于是以真谱居中的极限均值是 $\kappa f''/c^{5/2}=-\pi^2/(8c^{5/2})$，方差是 $(7/4)^2(3/4)=147/64$。均方误差平衡带宽下，标准化后仍不能忽略这点负偏差。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**练习 16.5 解。** $\sqrt{n/M}$ 为 $n^{3/8}$ 量级，而偏差上界是 $O(M^{-2}+n^{-1})=O(n^{-1/2})$，相乘为 $O(n^{-1/8})\to0$。因为 $f(\omega)>0$ 且估计一致，渐近标准误中的真谱可换为估计（若有限样本为负，可用绝对值当尺度）。写 $\widehat f=\widehat f_{n,M}(\omega)$，名义 $95\%$ 的逐点区间是
$$
\widehat f\ \pm\ z_{0.975}|\widehat f|\sqrt{\tfrac34 M/n},
$$
其中 $z_{0.975}$ 是标准正态的 $0.975$ 分位数。逐点是指固定这一个 $\omega$，没有同时覆盖其余频率的结论。

</div>

## 第十七章　频谱点很多，怎样给每个峰同一张误差账

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**17.1** $G_3(0)=5/3,G_3(1)=-2/3$，且 $w_1(1)=1/2$，故估计为 $(5-2\cos\omega)/3$，在给出的三处依次为 $1,5/3,7/3$。二次型的对角项给 $5/3$，相邻两对的贡献合为 $2(\cos\omega/6)(2\cdot(-1)+(-1)\cdot0)=-2\cos\omega/3$，与直接计算一致。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**17.2** 在 $0$，对角都是 $1/3$，四个邻对角项都是 $1/6$，故 Frobenius 范数平方为 $3/9+4/36=4/9$。三阶链的邻接矩阵特征值为 $\sqrt 2,0,-\sqrt 2$，由行列式 $\lambda(\lambda^2-2)$ 可得，所以 $A_0$ 的谱范数是 $1/3+\sqrt 2/6$。在 $\pi/2$ 矩阵只剩对角 $I/3$，两种量分别为 $1/3,1/3$。统一上界为 $(2M+1)/n=1$（平方 Frobenius 项）及 $(M+1)/n=2/3$；它们在两处都不必取等。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**17.3** 估计量是 $n^{-1}\sum_t X_t^2$，所以 $n\widehat f_{n,0}/\sigma^2$ 恰服从自由度为 $n$ 的 $\chi^2$ 分布。此时 $B=\sigma^2 I/n$，$V=\sigma^4/n,H=\sigma^2/n$，(17.1) 的双尾阈值为 $2\sigma^2(\sqrt{x/n}+x/n)$，中心是 $\sigma^2$。估计量在各频率完全相同且非退化，谈不上独立。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**17.4** 中心化量是 $Y=2Z_1^2-Z_2^2-1$。两项独立；由正态密度积分，
$$
\mathbb E e^{tY}=e^{-t}(1-4t)^{-1/2}(1+2t)^{-1/2},
\qquad -\tfrac12<t<\tfrac14.
$$
过任一端点时，至少一项的正态积分不再收敛。这里 $V=5,H=2$，所以阈值为 $2\sqrt{5x}+4x$，失败概率上界为 $2e^{-x}$。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**17.5** $2K/\alpha=800$，代得
$$
2G\left(\sqrt{\frac{9\log800}{120}}+\frac{5\log800}{120}\right).
$$
把单点的 $x=\log(2/.05)=\log40$ 使每点的失败概率仅有限制在 $.05$；给 $20$ 点直接作并集，上界会放大到 $1$，不能承诺总体失败率不超过 $.05$。取 $\log800$ 相当于给每点预留 $.05/20$。

</div>

## 第十八章　从一排网点到整条谱曲线，误差怎样跨过网眼

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**18.1** $\sum_h|\gamma(h)|=\gamma(0)(1+2\sum_{h\ge1}2^{-h})=3\gamma(0)$，所以可取 $G=3\gamma(0)$。由 $\sum_{h\ge1}h x^h=x/(1-x)^2$，$L=2\gamma(0)\sum_{h\ge1}h2^{-h}=4\gamma(0)$。偏差上界为 $4\gamma(0)(1/10+1/100)=0.44\gamma(0)$。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**18.2** 用 $p(\omega)=1-\cos(K\omega)$。在 $2\pi j/K$ 上是零，在两点中间的 $\pi/K$ 处是二（$K=1$ 时沿整圈把唯一网点视为首尾）。它的次数 $M=K$，因此 $a_{K,M}=\pi(K+1)>1$，不满足移项时要求的正分母条件。只保证计算了网点，不保证网足够密。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**18.3** $a_{K,M}=6\pi/64=3\pi/32<1$。所以圆周最大值不超过 $2/(1-3\pi/32)\approx2.835$，比直接乘二所得的 $4$ 更紧。用具体分母可以保留加密网格已经带来的收益。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**18.4** $x=\log(10240)\approx9.2341$，$U\approx 0.08090$。因为 $a_{K,M}=72\pi/512\approx0.44179$，随机项扩到整圈后为 $U/(1-a_{K,M})\approx0.14493$。偏差为 $0.1(1/9+1/100000)\approx0.01111$，故半宽约 $0.15604$。估计值 $0.1$ 处，下端截到零，上端约 $0.25604$。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**18.5** 两个谱都非负且至多为二；第二个可以由 $aZ_t+bZ_{t-n-1}$ 产生，其中 $Z$ 为标准正态白噪声，取 $a=(\sqrt{1+\delta}+\sqrt{1-\delta})/2$、$b=(\sqrt{1+\delta}-\sqrt{1-\delta})/2$，则 $a^2+b^2=1$、$2ab=\delta$。这两种模型只在滞后 $\pm(n+1)$ 的协方差上有差别。长度 $n$ 的记录只用到绝对值至多 $n-1$ 的滞后，所以高斯样本的协方差矩阵同为单位阵，整个分布相同。设 $C_j$ 是置信带完整覆盖 $f_j$ 的事件，在公共分布下各有至少 $1-\alpha$ 的概率，故 $C_0\cap C_1$ 至少有 $1-2\alpha$ 的概率。在交事件上，带在 $\omega=0$ 处必须同时容纳 $1$ 与 $1+\delta$，最大宽度至少 $\delta$。这个例子的 $\sum_h|h|\,|\gamma(h)|=(n+1)\delta$，不会被一个固定的 $L$ 包住。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**19.1。** 依递推，前三个 $a$ 为 $(1/4,5/32,15/128)$，前三个 $b$ 为 $(-1/4,-3/32,-7/128)$。卷积的一阶为 $1/4-1/4=0$；二阶为 $5/32-1/16-3/32=0$；三阶为 $(15-5-3-7)/128=0$。计算的前提是 $a_0=b_0=1$，不应省掉每阶中乘第零项的两份。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**19.2。** 由 Gamma 递推，$\rho(k+1)/\rho(k)=(k+d)/(k+1-d)$。用 $\rho(0)=1$、$d=1/4$，得 $\rho(1)=1/3$、$\rho(2)=(1/3)(5/7)=5/21$。AR(1) 的相关函数按固定比率递减，首阶匹配的是参数 $1/3$，其二阶为 $1/9$，小于 $5/21$。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**19.3。** 对每个预给相对误差，$\delta$ 足够小后，$f(\omega)$ 可在 $0<|\omega|\le\delta$ 上由相应常数倍的 $\sigma^2|\omega|^{-2d}$ 上下夹住。对偶函数积分，用 $m(d\omega)=d\omega/(2\pi)$，得
$$
\nu([-\delta,\delta])\sim\frac{\sigma^2}{\pi(1-2d)}\delta^{1-2d}.
$$
因为 $1-2d>0$，面积会趋零。无界的是单位频宽的密度，不是越来越小区间内的概率质量。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**19.4。** 由同一 Gamma 比渐近，$a_j^2\sim 1/(\Gamma(1/2)^2 j)=1/(\pi j)$。有限截断的方差是 $\sigma^2\sum_{j=0}^{M-1}a_j^2$。对大 $j$ 用 $(1\pm\eta)/(\pi j)$ 夹住尾和，再令 $\eta\downarrow0$，得 $\operatorname{Var}(X_t^{(M)})\sim(\sigma^2/\pi)\log M$。据此这一配方不可能在 $L^2$ 中有极限，不能沿用本章的有限方差构造。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**19.5。** 谱乘上 $|1-e^{-i\omega}|^2$，所以密度是 $\sigma^2|1-e^{-i\omega}|^{2-2d}$。展开差分的乘积得到 $\gamma_Y(k)=2\gamma(k)-\gamma(k-1)-\gamma(k+1)$。对 $k\ge1$，利用相邻的 Gamma 比，
$$
\frac{\gamma_Y(k)}{\gamma(k)}
=2-\frac{k-d}{k-1+d}-\frac{k+d}{k+1-d}
=-\frac{(1-2d)(2-2d)}{(k-1+d)(k+1-d)}<0.
$$
因而滞后尾为 $O(k^{2d-3})$，足以绝对可和。把 $\gamma_Y(k)$ 从 $-N$ 到 $N$ 相加，内部项抵消，只留 $2(\gamma(N)-\gamma(N+1))$，它趋于零。差分后的方差仍为正；和为零是所有滞后的合计，不是每一期都没有扰动。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**20.1。** 第十九章给 $\gamma(1)/\gamma(0)=1/3$、$\gamma(2)/\gamma(0)=5/21$。故 $\operatorname{Var}(U_2)/\gamma(0)=2+2/3=8/3$，而 $\operatorname{Var}(U_3)/\gamma(0)=3+4/3+10/21=101/21$。误作独立分别只给 $2,3$，漏掉的是所有不同时间读数的正协方差，不是单个读数的方差。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**20.2。** 对 $d=1/4$ 和 $\lambda=1/4$，命题 20.3 给 $(3/2)(1/4)^{1/2}-(1/2)(1/4)^{3/2}=3/4-1/16=11/16$。若保留 $\lfloor\sqrt n\rfloor$ 个滞后，则 $L_n/n\to0$，保留比例趋零；尽管保留了越来越多的项，遗漏部分在正确的尺度上仍占几乎全部。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**20.3。** 改用 $\widehat d$ 后，原标准化量多乘了 $\exp(-(\widehat d-d)\log n)$，它按概率趋于 $e^{-c}$。所以均值极限是 $\mathcal N(0,e^{-2c}V_d)$。再除以一致估得的 $\sqrt{V_d}$，极限方差为 $e^{-2c}$。若用标准正态的 $z=z_{1-\alpha/2}$ 把这个标准化量截在 $[-z,z]$ 内作区间，覆盖率趋于 $2\Phi(ze^c)-1$；只有 $c=0$ 才给所用的标称覆盖率 $1-\alpha$。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**20.4。** $\mathbb E H^2=1$，所以每个 $\varepsilon_t$ 均值零、方差一，不同时刻的协方差为 $\mathbb E H^2\mathbb E[\eta_t\eta_s]=0$。因而第十九章的 $L^2$ 构造和所有二阶计算不变。记标准正态驱动下的分数过程为 $X_t^\eta$，原过程是 $H X_t^\eta$。给定 $H=0$，缩放后的均值总是零；给定 $H=\sqrt2$，它趋于方差 $2V_d$ 的正态。无条件极限是两者各半的混合，在零处有原子，尽管方差仍是 $V_d$，并非正态。共同的 $H$ 让扰动只是不相关，不能用独立三角阵的证明。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**20.5。** 在零频，相位因子全为一，所以 $I_n(0)=U_n^2/n$，其期望为 $\operatorname{Var}(U_n)/n\sim V_d n^{2d}$。高斯情形 $U_n$ 是均值零的正态且方差正，因此上述比例精确服从 $\chi^2_1$。若改用去样本均值的数据，则全部读数之和恰为零，周期图零频点按定义是零。这个零只来自去均值的操作，不能用来推断产生记录的过程在零频附近没有长记忆。

</div>


## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

由 $\kappa_1=\gamma(1)/\gamma(0)$ 得 $\kappa_1=1/3$、$\phi_{1,1}=1/3$，且 $v_1=3(1-1/9)=8/3$。第二步的两端残差协方差是 $0-(1/3)\cdot1=-1/3$，故 $\kappa_2=(-1/3)/(8/3)=-1/8$。系数为 $\phi_{2,1}=(1/3)(1+1/8)=3/8$、$\phi_{2,2}=-1/8$，方差 $v_2=(8/3)(1-1/64)=21/8$。最后 $\det G_3=v_0v_1v_2=21$。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

若前 $p$ 阶 $\kappa$ 都为零，按 (21.1) 归纳各阶预测系数全为零，而逆向公式给每个 $\gamma(j)=0$（$1\le j\le p$）。反过来，若各阶 $\gamma(j)$ 都为零，每一步 $C_j$ 的两项都为零，故 $\kappa_j=0$。若只知最后一步为零，则 $\gamma(p)$ 可由更低滞后项解释而不必本身为零。例如因果 AR$(1)$ 的总体 $\kappa_2=0$，但当系数 $r\ne0$ 时 $\gamma(2)=r^2\gamma(0)>0$。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

$v_1=\gamma(0)(1-\rho_1^2)$，且 $C_2=\gamma(0)(\rho_2-\rho_1^2)$，所以第二个偏自相关为 $(\rho_2-\rho_1^2)/(1-\rho_1^2)$。$G_3$ 正定等价于该数绝对值小于一，即
$$
2\rho_1^2-1<\rho_2<1.
$$
达到任一端点时两端残差在去掉中间观测后完全正相关或完全负相关，$F-\kappa_2 B$ 的方差 $v_2$ 等于零。它不是说 $v_1$ 也一定为零，因为已要求 $|\rho_1|<1$。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

$G_p$ 的对角元为 $a=v(1+\theta^2)$，邻对角元为 $b=v\theta$，其余为零。设 $D_p=\det G_p$，首行展开给 $D_p=aD_{p-1}-b^2D_{p-2}$，$D_0=1,D_1=a$；代入递推可验 $D_p=v^p\sum_{j=0}^{p}\theta^{2j}$。正规方程右边是 $(b,0,\ldots,0)^\top$，因此最末系数是 $b(G_p^{-1})_{p1}$。删除第一行与最后一列所得余子式矩阵是对角为 $b$ 的上三角，给 $(G_p^{-1})_{p1}=(-1)^{p-1}b^{p-1}/D_p$。于是
$$
\kappa_p=(-1)^{p-1}\frac{\theta^p}{\sum_{j=0}^p\theta^{2j}}.
$$
在 $\theta\ne0$ 时每个有限阶都非零。MA$(1)$ 的普通自协方差在一阶后截断，但偏自相关不是同一量。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

因果性使 $e_t$ 与任意过去读数不相关，因此二阶预测系数恰为 $(0.4,0.2)$，误差方差 $v_2=1$。由 (21.1)，$\kappa_2=0.2$，而 $\phi_{2,1}=\kappa_1(1-\kappa_2)$，所以 $\kappa_1=0.4/0.8=1/2$。由误差递推倒解，
$$
v_1=1/(1-0.2^2)=25/24,\qquad
v_0=v_1/(1-1/4)=25/18.
$$
更老的变量不会改变预测，因为剩余误差 $e_t$ 已经垂直于全部过去；因此 $\kappa_p=0,\ v_p=1$ 对 $p>2$ 成立。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

$\kappa_1=(1/2)/2=1/4$，$v_1=2(1-1/16)=15/8$。代入 (22.2)，最优谱为
$$
f_*(\omega)=\frac{15/8}{1-(1/2)\cos\omega+1/16},
$$
最大值为 $\log(15/8)$。对应 AR$(1)$ 的滞后递推给 $\gamma_*(2)=\kappa_1\gamma(1)=1/8$。最初只知道原表的 $\gamma(0)$ 和 $\gamma(1)$；第二阶协方差 $1/8$ 是这个准则选的补全，未必是原来的真协方差。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

$\phi_{2,1}=(1/2)(1+1/4)=5/8$，$\phi_{2,2}=-1/4$，故 $A_2(z)=1-(5/8)z+(1/4)z^2$。$v_2=(1-(1/2)^2)(1-(1/4)^2)=45/64$。判别式为 $(5/8)^2-1=-39/64<0$，两个根共轭、乘积为 $4$，所以各自模长为 $2>1$。一般不必显式求根：两个反射系数都严格位于 $(-1,1)$，引理 22.1 就保证稳定。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

由于 $\min f_*>|\delta|$，扰动谱仍处处正。归一化圆周测度下 $\cos(k\omega)$ 仅有 $\pm k$ 两个频率的 Fourier 系数，所以对所有 $0\le j\le p$，它与 $e^{ij\omega}$ 相乘的积分为零。这证明两者满足完全一样的已知矩约束。另一方面，$\delta\ne0$ 使两谱在正测度集上不同，定理 22.3 的唯一性给 $\mathcal H(f_\delta)<\mathcal H(f_*)$。这些高于 $p$ 的谱变化（等价于未知高阶自协方差）并没有被原数据排除。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

知道到第 $p$ 阶时，最优值为 $\log v_p$；加一阶后为 $\log v_{p+1}$。由方差递推，后者减前者为
$$
\log(v_{p+1}/v_p)=\log(1-\kappa_{p+1}^2)\le0.
$$
只有新观测端点在剔除中间记录后与当前端点没有相关，即 $\kappa_{p+1}=0$ 时，这个谱约束才不再降低目标值；该步新增的系数为零，已有系数与误差方差不变。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

若存在非负密度 $f$，则 $\int(1-\cos\omega)f(\omega)\,dm=\gamma(0)-\gamma(1)=0$。非负函数 $1-\cos\omega$ 除零频之外严格为正，因此 $f=0$ 几乎处处，矛盾于 $\int f\,dm=1$。若允许谱原子，取所有时刻读数都为同一个均值零、方差一的随机变量 $Y_t=U$，其所有自协方差均为一，谱为零频的单位原子。此时 $G_2$ 奇异、$v_1=0$，且 $1-z$ 在单位圆上有根，所以式 (22.2) 的正连续密度和整个最大化论证都不能直接套用。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**练习 23.1 解答。** 由 (23.3)，$\int\log|1-ae^{-i\omega}|^2\,dm=0$，故 $\int\log f\,dm=\log s$，$v_\infty=s$。取残差 $X_0-aX_{-1}$，其谱侧能量为 $\int |1-ae^{-i\omega}|^2 f\,dm=s$，已经达到所有次数的下确界。因而一期的预测系数就是 $a$；不需要先假设原读数来自某个指定的独立噪声构造。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**练习 23.2 解答。** 频带 $[-\pi/2,\pi/2]$ 占 $m$ 的一半，故 $v_0=\int f\,dm=1$。另一半频带上 $f=0$，所以 $\int\log f\,dm=-\infty$，$v_\infty=0$。对任一归一残差多项式，除有限多个圆周根外，$|P|^2$ 在正频带上为正，因此积分不可能为零；有限阶最优残差由有限维投影达到，所以 $v_p>0$。可预测性来自过去窗口趋于无穷，不表示有一个有限阶线性递推可以无误差预测。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**练习 23.3 解答。** 密度 $f=v$，故 $v_\infty=v$。有限阶时，过去的协方差矩阵为 $v I_p+t\,\mathbf1\mathbf1^\mathsf T$，右侧协方差向量为 $t\mathbf1$。所以每个预测系数为 $t/(v+pt)$，误差方差是 $v+t-pt^2/(v+pt)=v+vt/(v+pt)$；$p=0$ 同样给 $v+t$。奇异谱只给有限过去留下一笔估计偏移的误差；足够长的过去将它消除，白噪声本身的误差不变。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**练习 23.4 解答。** 谱的零点只有 $\omega=0$，邻近 $f(\omega)\asymp s\omega^2$，故 $\log f$ 只有可积的对数奇性。由 (23.3)，$\int\log f\,dm=\log s$、$v_\infty=s$。展开 $|1-e^{-i\omega}|^2$ 得 $\gamma(0)=2s,\gamma(1)=-s$，所以 $v_1=2s-s^2/(2s)=3s/2$。一段正测度的零频带把平均对数降到负无穷；一个对数可积的点零没有这一效果。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**练习 23.5 解答。** 两个多项式的系数逐项互为共轭，所以乘积的系数为实且常数项仍为一。在 $z=e^{-i\omega_0}$ 时 $P_{+,N}(z)=0$，而 $z=e^{i\omega_0}$ 时 $P_{-,N}(z)=0$，故没有奇异能量。按 Parseval，$\|P_{\pm,N}-1\|_{L^2(m)}=1/\sqrt N$，同时圆上 $|P_{\pm,N}|\le2$。因此
$$
\|P_{+,N}P_{-,N}-1\|_2
\le 2\|P_{-,N}-1\|_2+\|P_{+,N}-1\|_2\le3/\sqrt N.
$$
其连续部分能量 $v\|P_{+,N}P_{-,N}\|_2^2$ 遂趋于 $v$；有限次数只要足够大，就可把两条谱线上贡献的能量一并去掉而几乎不改变白噪声的能量。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**练习 24.1 解答。** $A(z)=e^{az+bz^2}$，$g(z)=e^{-az-bz^2}=1-az+(\tfrac12a^2-b)z^2+\cdots$，所以 $g_1=-a,\ g_2=a^2/2-b$。$\sigma^2=e^\mu$，且 $a_0=1,a_1=a$，两步误差只含系数分别为 $1,a$ 的两个尚未观测到的创新，其方差为 $e^\mu(1+a^2)$。只有在 $a^2=1$ 时，数值才恰好等于两次一步误差相加。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**练习 24.2 解答。** 有 $g(z)=(1-\phi z)/(1+\theta z)=1-(\theta+\phi)z/(1+\theta z)$，所以 $g_j=-(\theta+\phi)(-\theta)^{j-1}$。于是
$$
0\le v_p-\sigma^2
\le \|f\|_\infty\,(\theta+\phi)^2\frac{|\theta|^{2p}}{1-\theta^2},
\qquad \|f\|_\infty\le\sigma^2\frac{(1+|\theta|)^2}{(1-|\phi|)^2}.
$$
$p\ge1$ 时 $\theta=0$ 也正确，尾和直接为零。若 $\theta+\phi=0$，分子与分母相消，谱是常数、序列为二阶意义的白噪声，所有有限阶误差也等于 $\sigma^2$。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**练习 24.3 解答。** $v_0=\gamma(0)=\sigma^2/(1-\phi^2)$，而 $v_p=\sigma^2$ 对每个 $p\ge1$ 成立，因为一期已达到全部过去误差。因此对 $n\ge1$，$D_n/(\sigma^2)^n=(1-\phi^2)^{-1}$。另一方面 $\kappa_1=\gamma(1)/\gamma(0)=\phi$，以后每期误差都不下降，故由误差递推有 $\kappa_j=0$ 对 $j\ge2$。代进乘积式只余同一个因子。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**练习 24.4 解答。** 令 $E_n=D_n/(\sigma^2)^n$。归一化 Toeplitz 主对角是 $1+\theta^2$、两侧第一对角是 $\theta$。沿最末行展开，子式给 $E_n=(1+\theta^2)E_{n-1}-\theta^2E_{n-2}$，$E_0=1,E_1=1+\theta^2$。归纳得 $E_n=\sum_{k=0}^n\theta^{2k}$；$|\theta|<1$ 时趋于 $1/(1-\theta^2)$，而 $|\theta|=1$ 时就是 $n+1$。两种情况下 $v_p=\sigma^2 E_{p+1}/E_p\to\sigma^2$，后者虽然能达到同一最终误差，累积的误差却没有可归一化到有限常数。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**练习 24.5 解答。** Toeplitz 阵为 $vI_n+t\,\mathbf1\mathbf1^\mathsf T$，沿常向量特征值为 $v+nt$，其余为 $v$，故 $D_n=v^n(1+nt/v)$（$n=0$ 的约定也相同）。比值给 $v_p=v+vt/(v+pt)$。第 23 章给 $v_\infty=v$，但这里谱仍含原子，因此不能按 (24.2) 用 $f=v$ 推断整个序列是白噪声：那是只把连续成分留下了。虽然密度因子的逆系数尾为零，当前有限窗口还没有完全识别随机偏移，(24.4) 的无奇异谱假设不可省略。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

第一条留下 $A$，第二条扣去 $A$ 留下 $B$，第三条已等于 $B$，第四条扣去 $B$ 留下 $C$。故 $e=(A,B,0,C)$、$d=(1,1,0,1)$，按零列约定
$$
L=\begin{pmatrix}1&0&0&0\\1&1&0&0\\0&1&1&0\\0&1&0&1\end{pmatrix}.
$$
单位下三角因子不改变秩，故秩是三。目标对这三个非零创新的投影系数分别为 $2,-1,3$，即
$$
2e_1-e_2+3e_4=2Z_1-Z_3+3(Z_4-Z_3).
$$
误差正好是与三者均正交的 $D$，方差为二。虽然 $\widehat Y$ 可改写为多套原读数系数，随机变量本身是唯一投影。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

第二创新为 $e_2=Z_2-Z_1$，方差是 $1+1-2=0$，故 $Z_2=Z_1$ 几乎处处。于是 $r=\mathbb E(Z_3Z_2)-\mathbb E(Z_3Z_1)=\mathbb E(Z_3e_2)=0$。若 $r=0$，取独立的中心化方差一变量 $A,B$，令 $(Z_1,Z_2,Z_3)=(A,A,B)$ 就得到给定的表；所以可行值恰为 $0$。此时 $d=(1,0,1)$，不能把中间为零解释为第三条也必须为零。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

从共同驱动得到 $\gamma(0)=6,\gamma(1)=3,\gamma(2)=2$，超过两期为零。$d_1=6$，$l_{21}=1/2$，$d_2=6-6/4=9/2$。第三行 $l_{31}=1/3$；扣去共同的第一创新以后，$l_{32}=(3-1)/(9/2)=4/9$，所以
$$
d_3=6-6/9-(4/9)^2(9/2)=40/9.
$$
第四行 $l_{41}=0$，$l_{42}=2/(9/2)=4/9$，$l_{43}=(3-8/9)/(40/9)=19/40$，故
$$
d_4=6-(4/9)^2(9/2)-(19/40)^2(40/9)=493/120 .
$$
三条实测创新依次是 $2,0,-2/3$，所以预测为 $(4/9)0+(19/40)(-2/3)=-19/60$。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

实际的 $1$ 与 $3$ 相差两期，故 $Z_1=X_1$ 和 $Z_2=X_3$ 不相关，虽然它们在观测列表中相邻。记 $Z_3=X_4$，三条创新为 $Z_1,Z_2,Z_3-Z_2/2$，方差依次为 $2,2,3/2$。目标 $X_5$ 只与 $Z_3$ 有协方差一；它与创新的协方差依次为 $0,0,1$。故预测为 $(2/3)(X_4-X_3/2)$，误差方差 $2-1/(3/2)=4/3$。虽然 $X_3$ 原本不直接与 $X_5$ 相关，减去它可以从 $X_4$ 中扣除对目标无用的成分。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

$\mathbb E A=0$，$\mathbb EA^2=\mathbb EA^4=2/3$，$\mathbb EA^3=0$。故共同矩为 $\mathbb E[A(A^2-2/3)]=0$，第二条最优线性预报为零，创新就是原来的两条；方差依次为 $2/3$ 和 $2/3-(2/3)^2=2/9$。然而 $Z_2$ 是 $Z_1$ 的平方减常数，给定 $Z_1$ 的条件期望就是 $Z_1^2-2/3$，非线性预测误差为零。正交没有从记录中抹掉这种非线性依赖。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

标准尺度协方差的对角为 $5/4$、非对角为 $1/2$。所以 $l_{21}=(1/2)/(5/4)=2/5$，$w_1=5/4$，$w_2=5/4-(2/5)^2(5/4)=21/20$。两个创新是 $2$ 与 $1-(2/5)2=1/5$，从而
$$
S(0)=\frac4{5/4}+\frac{1/25}{21/20}=\frac{68}{21},\qquad
w_1w_2=\frac{21}{16},\qquad
\widehat v=\frac{34}{21}.
$$
若假定开头的 $\epsilon_0=0$，两条按模型反算的输入是 $2,1-(1/2)2=0$，因为方差均为 $v$，标准尺度平方和成为 $4$。这种初始化同时使标准尺度行列式变为一，不能只把两种方法的平方和代换而保留相同的归一化项。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

$L=I$，$r=Fx=(0,2,0)^{\mathsf T}$、$d=F\mathbf1=(1,1/2,1/2)^{\mathsf T}$，$w=(4/3,1,1)$。均值公式的分子为 $1$，分母为 $3/4+1/4+1/4=5/4$，所以 $\widehat\mu=4/5$，不是普通平均 $1$。中心化平方和为 $4-1^2/(5/4)=16/5$，尺度估计为 $16/15$。给定第一条时，$Y_1$ 的平方项（这里为 $(3/4)\mu^2$）及其密度归一化均不计入；第一条的实际数值依然在第二条的条件均值里，不能把 $X_1$ 从差分中删掉。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

$Y_1=U_1$，$Y_2=U_2-\varphi_1U_1=\epsilon_2+\theta\epsilon_1+\varphi_2U_0$，$Y_3=\epsilon_3+\theta\epsilon_2$，$Y_4=\epsilon_4+\theta\epsilon_3$。因此第一项协方差直接由平稳性得到 $\gamma(1)-\varphi_1\gamma(0)$。第二项为零，因为 $U_1$ 只由不晚于时点一的扰动生成。第三项只共享 $\epsilon_2$，其协方差为 $\theta v$；$\varphi_2U_0$ 对这一项无贡献，但对第一项及第二条方差通常有贡献。尤其在 $\varphi_2\ne0$ 时未读的 $U_0$ 有正方差，不能把带有它的 $Y_2$ 当成后面各条的同一种移动平均变量。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

两套参数的零阶协方差分别是 $1(1+2^2)=5$ 与 $4(1+(1/2)^2)=5$；一阶都为 $2$，更远都为零。由于每个有限观测向量均为中心高斯且协方差相同，其分布相同。在互异有限时点上协方差正定：非零线性组合中最后一条的当前扰动不可能出现在较早的条目里。故两套精确密度相同。如果把 $\epsilon_0$ 固定为零，第一条改成 $\epsilon_1$，两者方差变为 $1$ 与 $4$。在零点的密度分别是 $1/\sqrt{2\pi}$ 与 $1/(2\sqrt{2\pi})$，不同反映的是另一个初始模型，并非平稳观测中的辨识。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

令 $g=t_2-t_1\ge1$、$a=\varphi_1$。重复代入 AR(1) 得
$$
U_{t_2}=a^gU_{t_1}+\sum_{j=0}^{g-1}a^j\epsilon_{t_2-j},
$$
和项与首条读数独立，方差为 $v(1-a^{2g})/(1-a^2)$。条件均值是 $\mu+a^g(X_{t_1}-\mu)$，条件方差就是上面的和项方差。第一条方差 $v/(1-a^2)$；与第二条创新方差相乘得行列式 $v^2(1-a^{2g})/(1-a^2)^2$。将两条误当相邻就会使用 $a$ 和 $v$，而不是 $a^g$ 和上述方差；$g>1$ 且 $a\ne0$ 时至少条件方差必错。

</div>


## 第二十七章

[返回本章](27_cross_spectra_and_noncausal_wiener_projection.md)

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

$E[X_t\overline{Y_{t-k}}]=E[Y_{t+1}\overline{Y_{t-k}}]$ 在 $k=-1$ 时为 $v$，其余为零。使 Fourier 积分返回该系数的互谱是 $v e^{i\omega}$，双边行 $W=e^{i\omega}$ 真正取到的就是 $Y_{t+1}$，误差零。任何不晚于 $t$ 的观测均与目标正交，故它们的闭线性张成也与目标正交；仅用过去和当前的估计是零，误差为 $\operatorname{Var}(X_t)=v$。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

记 $u=(1,1)^\mathsf T$，则 $S_{YY}=f uu^*$，$S_{XY}=fu^*$。$S_{YY}$ 的正特征值是 $2f$，单位特征向量为 $u/\sqrt2$；伪逆为 $uu^*/(4f)$。乘互谱得 $W_*=(1/2,1/2)$。所有等效行是 $(1/2+\alpha(\omega),1/2-\alpha(\omega))$，取 $\alpha$ 为有限可测分量（必要时只在加权闭包中解释）。两通道的频率系数和恒为 $1$，其差行总在谱零方向；均方距离为零。逐频算普通范数，$\|W\|^2=1/2+2|\alpha|^2$，故最小范数行正是 $\alpha=0$。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

在 $A$ 只剩第一观测的方差 $1$，有效二阶块为 $\begin{pmatrix}1&1/2\\1/2&1\end{pmatrix}$，特征值 $1\pm1/2$ 为正，另一方向零；在 $B$ 同理用 $3/4$ 替代 $1/2$，仍正半定。伪逆给 $W_*$ 在 $A$ 为 $(1/2,0)$、在 $B$ 为 $(0,3/4)$。两区误差谱为 $3/4,7/16$，各乘一半相加得 $19/32$。无需在频带外给不可见的通道求逆。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

联合谱是 $(1,a)^\mathsf T(1,a)$，正半定。除零点外，$W_*=a/a^2=1/a$，故普通平方积分含 $\int_0^\epsilon \omega^{-2}d\omega$，发散。但其加权平方能量 $W_*a^2W_*^*=1$ 几乎处处，且误差谱 $1-a^2/a^2=0$。将 $W_*$ 在 $a<b$ 的区域截成零，其中 $0<b\le1$，误差只剩该区的长度比例 $b$；这与最优估计存在于均方闭包并无冲突。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

扩展后的观测谱是旧 $2$ 阶谱与 $S_{UU}$ 的块对角和；目标互谱多出来的一项为零，因为所有时差交协方差均零，绝对连续谱的 Fourier 系数唯一。于是最优行变成 $(4/7,1/7,0)$，最小误差仍是 $4/7$。这些量完全由二阶联合谱确定，所有时差上的正交就够了；更强的统计独立与本题的线性最小误差无关。

</div>

## 第二十八章

[返回本章](28_causal_wiener_filter_via_innovations.md)

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

$Y_t=\sum_{j\ge0}a^j e_{t-j}$，而 $\eta_t$ 与每项创新正交，故 $K=\sum_{j\ge0}a^j z^j=(1-az)^{-1}$。从 $t$ 预测 $X_{t+h}$ 时只可保留创新 $e_{t-j}$ 的系数 $a^{h+j}$，故输出 $a^hY_t$。余项是 $\eta_{t+h}$ 和 $e_{t+h},\ldots,e_{t+1}$ 的加权和，误差为 $v+\sigma_e^2\sum_{j=0}^{h-1}|a|^{2j}=v+\sigma_e^2(1-|a|^{2h})/(1-|a|^2)$。$h=0$ 时求和为空，误差就是 $\eta_t$ 的方差 $v$。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

$K=2z^{-2}+z^{-1}+3-z$。双边使用所有系数，恢复 $X_t$，误差零。截止 $t$ 保留 $3e_t-e_{t-1}$，缺两项，误差 $2^2+1^2=5$；截止 $t+1$ 再加 $e_{t+1}$，误差 $4$；截止 $t+2$ 再加 $2e_{t+2}$，恢复全部，误差零。每个允许的创新都能因果由截止该时刻的 $Y$ 取出，不需要未来的 $Y$。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

只用一条观测的投影系数是 $\operatorname{Cov}(e_t,Y_t)/\operatorname{Var}(Y_t)=1/(5/4)=4/5$，其误差 $1-1/(5/4)=1/5$。无限滤波的常数项是 $1$，直接截短所得估计为 $Y_t$，误差是 $e_{t-1}/2$ 的平方均值 $1/4$。无限预测的最优系数本来配合其它观测一起抵消旧创新；只剩一条时需要重新求正规方程。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

尚不能用的是 $j=-(d+1),-(d+2),\ldots$，所以额外误差
$$
 R_d-R_\infty=\sigma_e^2|b|^2\sum_{j=d+1}^\infty |q|^{2(j-1)}
             =\sigma_e^2|b|^2\frac{|q|^{2d}}{1-|q|^2}.
$$
它与不等待时的比值是 $|q|^{2d}$。取 $q=1/2$，$d=3$ 时为 $1/64>1/100$，而 $d=4$ 时为 $1/256<1/100$，故至少四期。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

因为 $\sigma_e^2>0$，误差差值 $\sigma_e^2\sum_{j<0}|k_j|^2$ 为零，恰当且仅当每个负编号 $k_{-j}=E[X_t\overline{e_{t+j}}]/\sigma_e^2$ 为零。若观测自身是白噪声，可直接取 $e=Y$；各非零滞后互协方差皆零，故唯一可能有贡献的是当期观测，输出为 $E[X_t\overline{Y_t}]Y_t/E|Y_t|^2$。若当期也正交，则输出为零。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

共同趋势载荷列为 $(1,2,-1)^{\mathsf T}$。例如 $(2,-1,0)^{\mathsf T}$ 与 $(1,0,1)^{\mathsf T}$ 都使载荷为零，彼此不成比例，故张成二维协整空间。$X_{t,2}-X_{t,1}=S_t+v_t-u_t$ 仍含一个单位方差的累加趋势，由独立性，方差是 $t+2$。同涨同落并不保证取系数 $1,-1$ 就消掉趋势。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

差值动态是 $Z_t=Z_{t-1}/4+\eta_{t,1}-\eta_{t,2}$，创新方差为 $2$，故平稳方差为 $2/(1-1/16)=32/15$。用独立的当前创新可知一阶自协方差为 $(1/4)(32/15)=8/15$。$P$ 两行相同且每行平方和为 $5/9$，长期矩阵为 $P I_2 P^{\mathsf T}=\frac59\begin{pmatrix}1&1\\1&1\end{pmatrix}$。它在差方向上为零，即使单日的差还有噪声。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

$\tilde\alpha\tilde\beta^{\mathsf T}=\alpha L^{-\mathsf T}L^{\mathsf T}\beta^{\mathsf T}=\alpha\beta^{\mathsf T}$；且 $\operatorname{im}(\beta L)=\operatorname{im}\beta$。新误差矩阵为 $\tilde M=I+L^{\mathsf T}(\beta^{\mathsf T}\alpha)L^{-\mathsf T}=L^{\mathsf T}M L^{-\mathsf T}$，只是在误差空间换基。永久投影由像空间 $\ker\beta^{\mathsf T}$ 与核 $\operatorname{im}\alpha$ 唯一决定，二者不变；也可将新矩阵直接代进 $P$ 公式化简为原式。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

现在 $\beta^{\mathsf T}\alpha=1/2$，误差系数 $M=3/2$，所以
$$
\operatorname{Var}(Z_t)=2\sum_{j=0}^{t-1}(9/4)^j
=\frac85\bigl((9/4)^t-1\bigr).
$$
秩仍为一，但它只说明有一个反馈方向，不说明反馈把偏离拉回还是推得更远。若只看此模型，用 $(1,1)^{\mathsf T}$ 做组合得到有正方差创新的随机游走；它与爆炸差的创新不相关。任一非零线性组合至少保留一类非平稳波动，因此这里没有非零弱平稳组合。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

一阶差分的公共创新贡献为全一矩阵。两个白噪声的相邻差各增加方差 $2$，没有互协方差，因此 $\operatorname{Cov}(\Delta X_t)=\begin{pmatrix}3&1\\1&3\end{pmatrix}$，秩二。长差的方差矩阵除以 $h$ 为 $\begin{pmatrix}1&1\\1&1\end{pmatrix}+(2/h)I_2$，极限秩一；它给的是一条共同随机趋势。单步变化的秩把测量噪声也算进去了。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

累加得 $S=(1,0,2)$。所以 $D_n=5$、$S^{\mathsf T}Y=18$、$S^{\mathsf T}\xi=5$、$\xi^{\mathsf T}\xi=6$、$\xi^{\mathsf T}Y=17$。单列斜率为 $18/5$。联合回归的正规方程为 $5\tilde\theta+5\tilde\gamma=18$、$5\tilde\theta+6\tilde\gamma=17$，得 $\tilde\gamma=-1,\tilde\theta=23/5$。移除 $\xi$ 方向后 $D_n^*=5-25/6=5/6$，对应交叉内积为 $18-85/6=23/6$，相除得到同一斜率。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

对每个 $t$，$\mathbb E S_t^2=t$，故 $\mathbb E D_n=n(n+1)/2$，且 $\mathbb E I=\int_0^1 s\,ds=1/2$。方差是
$$
\operatorname{Var}(I)=4\int_0^1\int_0^t s^2\,ds\,dt=\frac13.
$$
这是严格正数，故归一化后的设计没有集中到常数。把设计用均值替代会丢掉混合正态中的随机尺度，即使在最简单的独立模型中也会丢掉。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

给定整组 $\xi$，$\hat\theta_n-\theta$ 为均值 $\gamma\sum S_t\xi_t/D_n$、方差 $\sigma^2/D_n$ 的正态。由 (30.6)，分子里的 $\sum S_t\xi_t$ 至少为 $\sum \xi_t^2/2>0$，故其均值严格为正，取正的概率严格超过 $1/2$。若 $\sigma=0$，只留下这个确定的条件偏移，故几乎必然 $\hat\theta_n>\theta$；虽然这个差仍按 $n^{-1}$ 缩小，有限样本里不会改变方向。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

由平方差 $S_t^2-S_{t-1}^2=2S_{t-1}\xi_t+\xi_t^2$，所以 $\sum S_{t-1}\xi_t=(S_n^2-\sum\xi_t^2)/2$。除以 $n$ 后联合布朗网格与大数律给极限 $(B(1)^2-1)/2$。正文的横坐标含当前增量，$\sum S_t\xi_t-\sum S_{t-1}\xi_t=\sum \xi_t^2$；除以 $n$ 后这个差仍趋于 $1$，所以替换不仅改符号，还会改变极限。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

新 $S_t/\sqrt n$ 同律于 $\omega B(t/n)$，故 $D_n/n^2\Rightarrow\omega^2 I$。交叉项仍 $O_p(n)$，而 $\sum\xi_t^2/n\to\omega^2$，所以 $D_n^*/n^2$ 极限也是 $\omega^2 I$。条件正态给极限 $\sigma G/(\omega\sqrt I)$；自由度只由设计秩决定，仍为 $n-2$，并不依赖于创新方差。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

只看 $Y_t$ 时，$X_t$ 与它独立，预测 $Y_{t+1}$ 的方差是 $4+3=7$；加入 $X_t$ 后只剩三。所以从 $X$ 到 $Y$ 的强度是 $\log(7/3)$，对应条件互信息 $\tfrac12\log(7/3)$。下一期 $X_{t+1}$ 是独立新息，只看 $X_t$ 或再看 $Y_t$ 都不改善，反向强度为零。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

$X^r=\xi$、$Y^r=3\xi+\epsilon$，$C=2$、$c=6$。基线最优预测是 $R$，$v_R=18+1=19$。加入 $X$ 后新增 $6X^r/2=3(X-2R)$，去掉了共享的 $\xi$，使 $v_F=1$。强度 $\log19$，条件互信息 $\tfrac12\log19$。回归新增的是 $X$ 中不由 $R$ 解释的那一部分，而不是直接加上三倍 $X$。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

条件于过去，新一对的分布不变。看到同一时刻的另一路，条件方差成为 $1-(3/5)^2=16/25$，条件互信息为 $-\tfrac12\log(16/25)=\log(5/4)$。过去和新一对独立，所以仅添入过去的另一路并不改善误差，两个方向都为零。前一结论允许看到同时刻的信息，不是用旧记录预测未来。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

目标乘 $a\ne0$ 后，两个预测及其残差都按 $a$ 缩放，二者条件残差方差共同乘 $a^2$，比值不变。源向量用可逆矩阵变换不会改变其提供的信息，完整条件方差不变，基线更不受影响。只保留部分线性组合则可能真的丢失信息，例如 $X=(X_1,X_2)$ 为独立标准高斯，目标 $Y=X_1+\epsilon$ 且 $\epsilon$ 独立；若只保留 $X_2$，原来由 $X_1$ 带来的预测增量就消失。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

目标的过去由更早的独立环境驱动，给定这段过去最优预测为零。加入 $X_t$ 后，$Y_{t+1}$ 与它的协方差为一，$X_t$ 的方差为二，所以新预测是 $X_t/2$，误差方差 $2-1/2=3/2$，原方差与新方差之比为 $4/3$。这个比值并不表示改写传感器 $X_t$ 的读数会改变未来的 $Y$；共享环境 $Z_t$ 没有因改写读数而改变。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

$A_2=A^2=\begin{pmatrix}1/4&3/16\\0&1/16\end{pmatrix}$，$Q_2=I+AA^\top=\begin{pmatrix}21/16&1/16\\1/16&17/16\end{pmatrix}$。粗步创新仍是高斯白噪声，但两个坐标的协方差是 $1/16$，所以在同一粗步内不独立。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

细步 $Z_{t+1}=Y_t+\varepsilon^Z_{t+1}$，基线已经含 $Y_t$，是否添入 $X_t$ 都只剩新息，强度为零。粗步 $Z_{t+2}=2X_t+\varepsilon^Y_{t+1}+\varepsilon^Z_{t+2}$，若不加 $X_t$，基线不能解释其方差四，加上两方差一的新息后共六；加 $X_t$ 后只剩二，所以强度 $\log(6/2)=\log3$。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

$A^2=I_2/9$，两条滞后交叉边都消失。$Q_2=I_2+AA^\top$，离对角为 $-ab=-1/12$，两方差是 $1+1/9+1/16=169/144$、$1+1/9=10/9$。相关系数 $\rho=(-1/12)/\sqrt{(169/144)(10/9)}=-3/(13\sqrt{10})$。这表明不会通过更早的源坐标改善预测，但同时刻的两个新息仍有统计联系。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

$Q_0=(15/16)I_2$，$Q_1=\begin{pmatrix}7/8&1/16\\1/16&15/16\end{pmatrix}$。二者粗步 $A_i^2=I_2/16$，粗创新方差均是 $(255/256)I_2$。在 $A_1$ 的细步模型中，两坐标的同刻平稳协方差为零、方差均一，扣掉第一坐标当前值后，第二坐标仍有方差一。它以系数 $1/4$ 进入第一坐标下一步，删去它使方差从 $7/8$ 升为 $7/8+1/16=15/16$。所求强度 $\log(15/14)$ 为正，虽不能由完整粗观测分布分辨。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

偶数点仍是方差一的白噪声，邻次协方差为零。非重叠平均的两项独立，方差各叠加权重平方，得到 $1/2$，相邻块没有共同数据，协方差零。滑动平均的方差同为 $1/2$，但相邻观测共享一个 $X$，两次权重都为 $1/2$，所以相邻协方差为 $1/4$。这点相关由记录方式产生，不是原白噪声跨期传递。

</div>


## 第三十三章

[返回本章](33_hermite_rank_and_memory_transition.md)

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

异阶配对期望为零，故第一问的协方差为零。二阶同阶协方差是 $2r^2$，每个标准正态的 $H_2$ 方差是二；除以边际标准差之积得到相关系数 $r^2$。因此反号相关经过平方也变成正相关。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

$H_4=x^4-6x^2+3$，故 $g=H_4+6H_2$，秩二，$\gamma_g(k)=24r(k)^4+72r(k)^2$。当 $\alpha=2/5$，$\delta=4/5$、$B_g=72c^2$，常数 $2B_g/[(1-\delta)(2-\delta)]$ 为 $600c^2$，方差首项是 $600c^2 n^{6/5}$。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

临界为 $m(1-2d)=1$，即 $d=(m-1)/(2m)$。较小的 $d$ 给绝对可和协方差和 $O(n)$ 方差，临界给 $n\log n$，较大给 $n^{2-m(1-2d)}$。三种秩的分界依次为 $0,1/4,1/3$。在第十九章 $0<d<1/2$ 的正幂尾假设中，秩一的 $d=0$ 不包含；若另取 $d=0$ 的白噪声，它不是这里的正幂尾临界，而直接有线性方差。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

协方差为 $2r(k)^2+\varepsilon^2 r(k)$。固定 $\varepsilon\ne0$，后项最终占主导，秩为一。正幂尾上，相等约要求 $r(k)\simeq \varepsilon^2/2$，对应 $k\simeq (2c/\varepsilon^2)^{1/\alpha}$；严格说，在该尺度乘任何固定正常数取滞后，两项比值趋于这个常数的相应幂。$\varepsilon$ 很小时所需滞后很大，而有限记录在此之前可能几乎只见平方项。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

$x^3=H_3(x)+3H_1(x)$，两份累积量不相关。对一次项 $3H_1$，$B=9c$、$\delta=1/3$，方差首项为 $(81c/5)n^{5/3}$。三次项的 $B=6c^3$、$\delta=1$，首项为 $12c^3n\log n$。因此归一化后后一项在 $L^2$ 中趋零，前一项仍为正态且方差趋 $81c/5$；总和趋于 $N(0,81c/5)$。

</div>

## 第三十四章

[返回本章](34_gaussian_square_sums_and_quadratic_limit.md)

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

协方差矩阵为 $(1-\rho)I+\rho\,\mathbf 1\mathbf 1^\top$，权为 $1+(n-1)\rho$ 及重复 $n-1$ 次的 $1-\rho$。方差是 $2([1+(n-1)\rho]^2+(n-1)(1-\rho)^2)=2[n+n(n-1)\rho^2]$。除以 $n$ 后，大权趋于 $\rho$；其他权重之和对应的随机量方差为 $2(n-1)(1-\rho)^2/n^2\to0$。所以只有一个中心平方留在极限里。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

$2\operatorname{tr}(R_n^2)=2n+4\sum_{k<n}(n-k)r(k)^2\sim4c^2n\log n$。命题 34.1 给 $Q_n/\sqrt{n\log n}\Rightarrow N(0,4c^2)$。事件 $|Q_n|/\sqrt n\le M$ 等价于落在 $[-M/\sqrt{\log n},M/\sqrt{\log n}]$；先夹进任意固定的零点邻域，再缩小邻域，极限质量为零，因为极限正态在零无原子。仅有发散方差并不推出质量远离有限区间：很小概率的巨大值就能使方差很大。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

方差为 $4/[(1/2)(3/2)]=16/3$。常数函数一的 $L^2$ 范数为一，其 Rayleigh 商是 $\int_0^1\int_0^1|s-t|^{-1/4}dsdt=2/[(3/4)(7/4)]=32/21$，最大特征权至少这么大。因权均非负，极限第三矩 $8\sum \mu_j^3\ge8(32/21)^3$，明确不是高斯的第三矩零。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

按距离 $u=|s-t|$ 积分，带内平方积分是 $2c^2\int_0^\delta (1-u)u^{-2\alpha}du=2c^2[\delta^{1-2\alpha}/(1-2\alpha)-\delta^{2-2\alpha}/(2-2\alpha)]$。对 $\alpha<1/2$ 它随 $\delta$ 收缩而趋零。若 $\alpha=1/2$，任意正宽度内已含发散的 $\int_0^\delta du/u$，目标核不在 $L^2$；此时应使用命题 34.1 的对数方差尺度。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

展开得到
$$
Y_j^2-1=a^2(X_j^2-1)+2a\sqrt{1-a^2}\,X_j\epsilon_j
 +(1-a^2)(\epsilon_j^2-1).
$$
交叉项序列的不同时间协方差为零，因为独立误差的乘积期望零；其单时点方差为一。末项未乘系数前的单时点方差是二，且各时点独立。两份和之间交叉协方差也为零，可对 $X$ 条件化，再用 $\mathbb E\epsilon_j(\epsilon_j^2-1)=0$ 或异时独立性。两份余项的合计方差为 $O(n)$，归一化后是 $O(n^{2\alpha-1})$，故在均方中消失，留下 $a^2 Q$。对应的新远滞后相关常数确实是 $a^2c$，与核公式相符。

</div>

## 第三十五章

[返回第三十五章习题](35_single_mean_change_cusum_and_bridge_scaling.md#习题)

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**解。** 总和为 $4$，前三个部分和为 $0,0,2$，故 $(C_1,C_2,C_3)=(-1,-2,-1)$。分母 $t(n-t)/n$ 依次是 $3/4,1,3/4$，因此残差减少量依次为 $4/3,4,4/3$。第 $2$ 个观测之后切开，两段恰为两个各自恒定的块，残差从全段的 $4$ 降到零，似然增益最大。确定这个位置不等于已经知道它在零假设下的扫描显著性。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**解。** 两个方差都是 $\sigma^2(2-2^2/8)=3\sigma^2/2$（另一项为 $\sigma^2(6-6^2/8)$，结果同样）。协方差是 $\sigma^2(2-2\cdot6/8)=\sigma^2/2$，相关系数为 $1/3$。除以各自的正标准差只改变量纲，不改变相关系数。因此即使每个 $Z_t$ 本身都是标准正态，联合分布也并非独立标准正态的乘积。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**解。** 对前两处用左段公式，得 $\mathbb E C_2=-2\cdot2\cdot7/10=-14/5$，$\mathbb E C_3=-2\cdot3\cdot7/10=-21/5$；第七处用右段公式，得 $\mathbb E C_7=-2\cdot3\cdot3/10=-9/5$。在 $\tau=3$ 处分母为 $\sigma\sqrt{21/10}$，故 $|\mathbb E Z_3|=2\sqrt{21/10}/\sigma$。正的均值跃升在中心累计和中表现为负峰，因为去掉的是夹在两水平之间的全段均值。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**解。** 令 $40[1-\Phi(x)]=0.05$，得 $x=\Phi^{-1}(0.99875)$。每个候选的双侧尾概率是 $2[1-\Phi(x)]$，超过门槛至少一次的概率不超过二十个各自尾概率的和，故这是有效但可能保守的门槛。联合界不使用相关系数，甚至不需要知道具体的桥协方差；但各边缘为标准正态仍依赖题设无变点与独立高斯已知方差的模型。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**解。** 每个 $n$ 的归一累积和在分布上等同于同一条标准桥的网格值。可把所有网格都读在同一条连续路径上；连续函数在闭区间上是一致连续的，当网格间隔趋零，网格最大绝对值几乎必然趋向全区间的上确界，因此在原问题中有分布收敛。这里没有再除以 $\sqrt{u(1-u)}$，端点值自然是零，无需截边。式 (35.5) 则让每个候选按自己的零假设标准差比较，并因此要避免分母在端点处消失，两种最大值的分布不会由同一门槛自动给出。

</div>

## 第三十六章

[返回第三十六章习题](36_multiple_mean_changes_and_exact_pruned_segmentation.md#习题)

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**解。** 全段 $P_4=4,Q_4=8$，所以 $c(0,4)=8-16/4=4$。前两点为零，$c(0,2)=0$；末两点的和为 $4$、平方和为 $8$，故 $c(2,4)=8-16/2=0$。两个子段均值相差 $2$，式 (36.3) 右端为 $(2\cdot2/4)2^2=4$，与拆段的收益一致。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**解。** 不切时 $c(0,4)=18-36/4=9$。在第二项之后切一次，残差为零，惩罚成本为 $\beta$；另两个单切点的残差为正。切两处以上时，残差非负且惩罚至少 $2\beta>\beta$，所以最优值是 $\min(9,\beta)$。$\beta<9$ 时唯一的最优切点是第二项之后；$\beta>9$ 时无切点；$\beta=9$ 时这两种不同切点数的拟合并列。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**解。** 前三个前缀均为常量零，所以 $V(1)=V(2)=V(3)=0$。在 $t=2$，$V(1)+c(1,2)=0=V(2)$，故对未来可以删 $s=1$，必要时用 $t=2$ 替代。终点 $4$ 不切的成本为 $9-9/4=27/4$；从 $s=1,2,3$ 作末段，候选成本分别是 $8,13/2,2$，最低仍从 $s=3$ 接上一个单点末段。所以 $V(4)=2$，最佳在第三项之后切一次。已经删掉的 $s=1$ 本来就不会影响该值。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**解。** 前四点不切的残差为 $200-400/4=100$；在第二项后切一次，残差为零且代价 $40$，所以 $V(4)=40$。$V(0)+c(0,4)=-40+100=60\ge40$，若误用即时剪枝会删除 $s=0$。但后一终点 $5$ 若从 $t=4$ 接上，只剩一个点，不符合最短段长。对五个点，不切的成本为 $300-100/5=280$；可行单切点只有 $2$ 或 $3$，二者的残差合计都为 $800/3$，加惩罚同为 $920/3>280$。多于一个切点则至少需六个点。故五点的真正最优是不切，正依赖于 $s=0$；即时删除它会出错。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**解。** 六点均值为 $7/2$，平方残差和为 $91-21^2/6=35/2<20$。所有前缀的不切残差不超过这个值，因为全段最优常数用在前缀上已经不超过全段损失，而前缀可另优化常数；任何有切点的成本至少 $20$，所以各前缀都不切最优。对 $s>0$，严格递增造成两段均值不同，式 (36.3) 严格，$V(s)+c(s,t)<V(t)$。$s=0$ 时同样因 $V(0)=-20$ 不能剪。故第 $t$ 个终点比较 $t$ 条边，总计 $1+2+\cdots+6=21$ 条。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

累积和依次为 $0,\log2,\log4$；似然和依次为 $1/2,(1+1/2)\cdot2=3,(1+3)\cdot2=8$。似然和在第 2 步达到 3 即停，累积和到第 3 步才达到 $\log3$。两规则都取达到阈值即停，不必严格越过它。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

$e^b=1000$，故 $\mathbb E_\infty T_C\ge1000$。头二十步的误报概率 $\mathbb P_\infty(T_C\le20)\le20/1000=1/50$。不能推出整个无限运行期的误报概率至多千分之一；定理的固定窗上界随 $N$ 变大，最终不再给小于 1 的控制，而平均时间大也不排斥最终必停。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

从 0 等第一次上行的平均时间是 3，所以 $u_0=3+u_1$。从 1 走一步，以 $1/3$ 到 2 停、以 $2/3$ 回 0，故 $u_1=1+(2/3)u_0$。合解为 $u_0=12,u_1=9$。通用下界是 $e^{2\log2}=4$；它控制的是最小可保证时间，不等于此链的精确值。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

变化后的对数似然均值为 $(2/3-1/3)\log2=\log2/3$。首达 $3\log2$ 时一步只可能上移 $\log2$，格点性给 $S_{H_b}=3\log2$。由命题 37.3 证明中的停止恒等式 $\mathbb E H_b=3\log2/(\log2/3)=9$。在线规则还比较真实起点前后的其他候选，并可能在变化前已停；对延迟的逐路径比较是上界，不是等号。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

把前 $km$ 次读数分为 $k$ 个不相交的 $m$ 长块。任一块全是 1 的概率为 $(1/3)^m$，各块独立。一旦某块全为 1，累积和从非负初值连升 $m$ 步，块结束时必达到阈值。因此
$$
 \mathbb P_\infty(T_C>km)\le(1-3^{-m})^k.
$$
令 $k\to\infty$，右边趋零，故最终误报概率是 1，尽管平均误报间隔随 $m$ 增加。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

初始优势比为零。按（38.2），$O_1=[(1/4)/(3/4)]\cdot2=2/3$，故 $p_1=2/5$。第二步 $O_2=[(2/3+1/4)/(3/4)]\cdot(1/2)=11/18$，故 $p_2=11/29$。第二条读数自身偏向未变化，尽管风险时钟又推进一步，此例综合后验仍下降。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

在第 2 步停，误报事件是 $\nu>2$，概率 $(3/4)^2=9/16$。只有 $\nu=1$ 才产生正延迟，此时晚一周期，故 $\mathbb E(2-\nu)^+=1/4$。合计风险为 $9/16+(1/2)(1/4)=11/16$。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

界（38.6）给 $p_*\in[2/5,10/13]$。当 $p=0.2<2/5$ 时严格应等；当 $p=0.8>10/13$ 时立即停可达最优风险；当 $p=0.65$ 时在这两个界之间，不能只靠界决定，须知观测密度所给的继续价值。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

阈值 $r/(r+c)=1/2$，$p_2=7/16<1/2$、$p_3=37/64>1/2$，故第 3 步是第一个最优日期。风险为 $27/64+(1/4)(0+1/4+7/16)=19/32$。由于 $p_t$ 严格递增并在 2 与 3 之间严格越过阈值，风险差在此前严格为负，之后严格为正，没有另一个确定日期能取同一最小值。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

对任意整数 $t\ge0$，在 $\{\nu>t\}$ 下，停止判据 $\{T=t\}$ 只看截至 $t$ 的数据与独立内部随机量，其律与无变化模型一致。因此 $\mathbb P_p(T=t,\nu>t)=(1-r)^t\mathbb P_\infty(T=t)$。对有限 $t$ 求和得到题式。若无变化律下期望有限，则 $T<\infty$ 几乎处处。函数 $x\mapsto(1-r)^x$ 严格凸，Jensen 不等式给 $\mathbb E_\infty[(1-r)^T]\ge (1-r)^{\mathbb E_\infty T}$，若 $T$ 非恒定即为严格不等；因此平均误报时间与几何先验下的误报概率不同。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

$A_t=\beta$ 是常数，故（39.2）给 $V_t=\omega\sum_{k\ge0}\beta^k=\omega/(1-\beta)$。于是 $X_t$ 只是同一常尺度乘独立的创新，严格平稳时不会出现由过去反馈产生的波动聚集。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

几何平均为 $\sqrt{(1/4)(9/4)}=3/4$，算术平均为 $5/4$。沿典型路径，乘积的对数每步平均趋于几何平均的对数，是负数，故级数收敛；但乘积期望由独立性等于 $(5/4)^k$，非负级数的均值发散。两种结论可以同时成立。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

$a=\alpha+\beta=1/2$。用 $\kappa=3$ 得 $a_2=\beta^2+2\alpha\beta+\alpha^2\kappa=3/8$。因此 $\mathbb EV_t=2$，由（39.3），$\mathbb EV_t^2=(1+2(1/2)2)/(1-3/8)=24/5$；当期创新独立，又有 $\mathbb EX_t^4=3(24/5)=72/5$。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

$A$ 等概率为 $1/10$ 和 $17/10$，所以几何平均平方为 $17/100<1$，即平均对数为负，严格平稳解存在。$\mathbb EA=9/10<1$，故 $\mathbb EX_t^2=\mathbb EV_t=10\omega$。然而 $\mathbb EA^2=[(1/10)^2+(17/10)^2]/2=29/20>1$，因此 $\mathbb EV_t^2=\infty$，虽然创新四阶矩有限，$X_t$ 的四阶矩仍无穷。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

两个递推的常数项抵消，第 $m$ 步之差为初始差乘以 $\prod_{j=0}^{m-1}A_j$。在平均对数为负时该乘积几乎必然趋零，故任意有限初始差都会消失。若初始差是确定的非零常数，绝对差的期望却为其绝对值乘 $(\mathbb EA)^m$；当算术均值大于一时，它反而增长。这不与路径收缩冲突。

</div>

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

由 $\mathcal F_{t-1}$ 的可测性，$\mathbb E[X_tX_{t-1}]=\mathbb E[X_{t-1}\mathbb E(X_t\mid\mathcal F_{t-1})]=0$，且两个均值都是零。若 $\alpha>0$、$\kappa>1$ 且有定理所需有限矩，$\gamma_1>0$，即两个平方正相关。独立的原变量不可能产生非零平方协方差，因此这时原变量虽不相关却不独立。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

正滞后之间每期乘 $\phi=1/2$，故 $\gamma_3=\gamma_1\phi^2=(14/5)/4=7/10$。除以 $\gamma_0=52/5$，第三期平方自相关等于 $7/104$。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

正滞后之间的比例为 $\phi=\alpha+\beta$，因此认出和为 $0.8$。对于固定的和，不同的 $\alpha,\beta$ 可以带来同样的衰减比例；首期协方差相对于零阶方差的大小等另外信息才有可能进一步区分二者。不能由比例一个数读出两个参数。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

创新平方恒为一，故 $A_t=\phi$ 也是常数，严格平稳解 $V_t=\omega/(1-\phi)$，进而 $X_t^2=V_t$ 是常量。$\kappa=1$，$\sigma_\eta^2=(\kappa-1)\mathbb EV_t^2=0$。虽然方差方程里仍写有反馈系数，实际没有平方大小冲击可以反馈。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

此时 $\phi=\alpha$，故 $Z_t=\alpha Z_{t-1}+\eta_t$，二阶上是 AR(1)。几何级数给 $\gamma_0=\sigma_\eta^2/(1-\alpha^2)$，$\gamma_k=\gamma_0\alpha^k$。若 $\gamma_0>0$，第 $k$ 期自相关就是 $\alpha^k$；若平方序列方差为零，则自相关没有定义，不能仅把比值形式照抄。

</div>


## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

$1-B^4=(1-B)(1+B)(1+B^2)$。$1-B$ 去掉常数频率的单位根；$1+B$ 消掉每格换号的方向（$BX_t=-X_t$ 时，$(1+B)X_t=0$）。剩下 $1+B^2$ 对应两个共轭根 $\pm i$。仅做普通差分不会消掉其余三个根。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

从末次位置水平出发，两步误差含两个未来冲击，三步误差含三个；它们共享前两个。方差为 $2\sigma^2$、$3\sigma^2$，协方差为 $2\sigma^2$，相关系数为 $2/\sqrt6=\sqrt{2/3}$。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

$X_{3,2}$ 与 $X_{5,2}$ 同属位置 2 的随机游走，共享前三个冲击，所以协方差是 $3\sigma^2$。$X_{5,3}$ 属于位置 3，两个位置的冲击相互独立，故第二项为零。是否共享同一位置的冲击，不能只靠相隔多少原始时钟格判断。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

季节差分是 $W_t-W_{t-s}$，方差为 $2\tau^2$。与下一次同位置差分 $W_{t+s}-W_t$ 比较，唯一共有的噪声 $W_t$ 以相反符号进入，协方差为 $-\tau^2$，相关系数为 $-1/2$。减去已知均值后残差为 $W_t$，其该滞后相关为零。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

第二位置的普通差分为 $X_{q,2}-X_{q,1}$。两者独立且各累积 $q$ 个同方差冲击，所以差的方差为 $2q\sigma^2$，不是随时间恒定的。季节差分则直接产生 $\varepsilon_{q,r}$；合回时序是原始互相独立、中心、同方差的白噪声。

</div>

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

$O=2^{-1/2}\begin{pmatrix}1&1\\1&-1\end{pmatrix}$，对称且正交，故逆等于本身。以 $Y_+,Y_-$ 表示两个新坐标，则原位置依次为 $(Y_++Y_-)/\sqrt2,(Y_+-Y_-)/\sqrt2$。第一个方向随两位置同向变动，第二个随它们反向变动。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

每个周期的增量协方差为 $\sigma^2 I_s$，而不同周期独立。两个水平的和共享前 $\min(q,v)$ 个周期的增量，因此协方差为 $\mathbf1\{i=j\}\sigma^2\min(q,v)$。不同坐标的水平彼此不相关，但没有额外分布假设时，不能据此宣称它们独立。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

原增量相同时，平均方向非零、交替方向为零；相反时，平均方向为零、交替方向非零。两坐标同时非零的概率为零，而各自非零的概率均为 $1/2$，不等于独立情况下的乘积 $1/4$。因此虽然由正交变换在该例中协方差为零，两个新方向仍有依赖。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

平均噪声为 $(W_{q,1}+W_{q,2})/\sqrt2$，方差为 $\tau^2$；交替方向的方差是 $2q\sigma^2+\tau^2$，因为随机游走与对比噪声独立。平均噪声跨周期是白噪声，差分后的相邻项共享一项符号相反的噪声，故一阶自协方差为 $-\tau^2$。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

相应行向量为 $(1,1,1,1)/2$、$(1,0,-1,0)/\sqrt2$、$(0,1,0,-1)/\sqrt2$ 和 $(1,-1,1,-1)/2$。内积给新向量 $(5,-\sqrt2,-\sqrt2,-1)^\top$。其平方范数 $25+2+2+1=30$，等于原向量的 $1+4+9+16$，与正交性一致。

</div>


## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

$A(3h)=(1/2)^3=1/8$，所以 $q(3h)=(1-1/64)/(2\theta)=63/(128\theta)$。由两段组合，$q(h)=3/(8\theta)$、$q(2h)=15/(32\theta)$，较早噪声乘 $A(2h)=1/4$ 后方差乘 $1/16$；相加得 $[3/128+60/128]/\theta=63/(128\theta)$。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

第 $i$ 段残差恰是只在 $[t_{i-1},t_i]$ 上积分的布朗增量函数。区间除端点外互不重叠，使这些确定性核的高斯积分独立；各自均值零、方差 $\sigma^2q(h_i)$，除以标准差即为独立标准正态。原始读数仍包含此前噪声，故不需要独立。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

零回复速度下 $A\equiv1,q(h)=h$，所以均值为 $x+h(y-x)/(h+k)$，方差为 $\sigma^2hk/(h+k)$。取题中数值给均值 $1$、方差 $2$。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

残差平方除以相应 $q$ 后是 $2,6$，故 $\widehat\sigma^2=(2+6)/2=4$。若两残差都为零，负对数似然只余 $\log\sigma^2$ 加常数，随 $\sigma^2\downarrow0$ 趋于负无穷；不存在正的极大似然估计。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

比值为 $q(2h)/q(3h)=[15/(32\theta)]/[63/(128\theta)]=20/21$。在联合高斯的投影中，扣去与右端残差成比例的一部分后，剩余噪声独立于右端残差；右端取何值只改条件均值，不改独立剩余噪声的方差。

</div>

## 第四十四章

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

基准为 $X_s=2+2B_s$，故 $\mathbb E_0X_s^2=4+4s$。积分得 $4\cdot3+2\cdot9=30$，前置系数为 $(1/2)^2/(2\cdot4)=1/32$，极限 $15/16$。零起点的表达式缺少由 $x_0^2$ 积分带来的 $12/32$。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

每段 $r-1=O(h_i)$，而函数 $r-1-\log r$ 在 $r=1$ 处值和一阶导数均为零，所以每段贡献 $O(h_i^2)$，总和是 $O(T|\pi|)$。条件均值差的平方除以方差则是 $O(h_i)$，前系数与左端状态平方相关；累加后的 Riemann 和一般不会消失。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

$e^{-C}=3/4$，故和至少为 $1-\sqrt{1-3/4}=1/2$。例如总判 $P$ 的规则在 $P$ 下错误率为零，在 $Q$ 下为 1；不等式约束的是两种错误相加，不是每项单独的下限。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

独立增量平方的方差为 $2h_i^2$，估计量的方差是 $\tfrac12\sum_i h_i^2\le\tfrac12(\max_i h_i)\sum_i h_i\le1/n$。用到的只有每段独立且总长为 2；各段等长不是条件。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

比值为 $\sigma_0^2q_0(h)/[\sigma_1^2q_1(h)]$，随 $h\downarrow0$ 趋于 $r_\star=\sigma_0^2/\sigma_1^2\ne1$。因 $r_\star-1-\log r_\star>0$，细划分的每段相对熵都有一个与段数无关的正下界（均值项非负），段数至少 $T/|\pi|$，故总相对熵趋于无穷。用增量平方和得到 $\widehat\sigma_\pi^2$，再选择离它较近的 $\sigma_j^2$；命题 44.1 保证这个规则在任一真模型下的错误概率都趋于零。

</div>


## 第四十五章　给一段有限时间序列挑窗：多少个窗能把能量留在同一频带

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

矩阵对角为 $2W$，非对角为 $\sin(2\pi W)/\pi>0$。单位和方向 $(1,1)/\sqrt2$ 与单位差方向 $(1,-1)/\sqrt2$ 分别为特征向量，特征值 $2W\pm\sin(2\pi W)/\pi$。取 $W=1/4$，带内能量分别为 $1/2+1/\pi$ 和 $1/2-1/\pi$。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

此时一阶对角线为 $1/\pi$、二阶为零，故最大特征值 $1/2+\sqrt2/\pi$，对应窗 $(1,\sqrt2,1)/2$，直接矩阵乘法可核对，其余特征值为 $1/2$ 和 $1/2-\sqrt2/\pi$。矩形窗 $(1,1,1)/\sqrt3$ 给 $1/2+4/(3\pi)$，因 $4/3<\sqrt2$，其漏量比最佳窗大。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

正位移中只有奇数有贡献，故
$$
D_n=\frac{2}{\pi^2}\left(\sum_{\substack{1\le r\le n\\ r\text{ 奇}}}r^{-1}
+n\sum_{\substack{r>n\\ r\text{ 奇}}}r^{-2}\right).
$$
前一项的和由总调和级数减去偶数项，等于 $\frac12\log n+O(1)$。后一项有界，得所求结果。它的首项系数是统一上界对数系数的一半，不矛盾；统一界没有利用这个特殊带宽消掉所有偶数项的事实。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

将原窗 $v_t$ 改为 $\widetilde v_t=e^{2\pi i\omega t}v_t$，则 $F_{\widetilde v}(\xi)=F_v(\xi-\omega)$。这是单位变换，既将原带平移到新带，也保留正交性；对应的集中矩阵酉共轭，故最佳带内能量不变。新窗一般是复的，正是移动到单个非零中心频带时所需的相位变化。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

若其中有 $J$ 个窗漏量超过 $\delta$，则 $J\delta\le\sum_{j\le m}(1-\lambda_j)=m\bar L_m$，所以 $J/m\le\bar L_m/\delta\le4D_n/(m\delta)$。当 $m/\log n$ 足够大，这说明坏窗的比例小；平均界没保证每个窗都小漏量，尤其不能用它宣称最后一条窗与第一条一样好。

</div>

## 第四十六章　多条窗平均以后，漏进来的频率和随机误差各剩多少

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

由独立复高斯平方模，$2m\widehat f_m/f_0\sim\chi^2_{2m}$：每条复窗给两个实高斯平方的自由度。以 $\chi^2_{\nu,p}$ 表示第 $p$ 分位数，反解枢轴不等式得到
$$
\left[\frac{2m\widehat f_m}{\chi^2_{2m,1-\delta/2}},
\frac{2m\widehat f_m}{\chi^2_{2m,\delta/2}}\right].
$$
这里 $f_0>0$，且白噪声和圆对称条件都用在独立指数表示中。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

零频输出 $Y_j$ 由于正交而独立，各为实 $\mathcal N(0,f_0)$，故 $m\widehat f_m/f_0\sim\chi^2_m$，方差为 $2f_0^2/m$；复白噪声的方差为 $f_0^2/m$。在零频，实序列没有另一条独立虚部供计数，虽然计算过程也沿用傅里叶记号，随机自由度却只有 $m$。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

全圆周上的 Lipschitz 常数至多 $2\pi|b|$，振幅为 $2|b|$，故偏差上界为 $2\pi|b|W+2|b|\bar L_m$。取 $W_n=n^{-1/3}$，有 $m_n\asymp n^{2/3}$、$\bar L_m=O(n^{-2/3}\log n)=o(n^{-1/3})$。所以偏差平方 $O(n^{-2/3})$，两类高斯方差界都为 $O(n^{-2/3})$，从而同阶的均方误差上界对频率统一成立（这不是同时置信带）。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

同一时点方差为 $a$、相邻协方差为 $b/2$，调制只改变非对角项的相位，模仍为 $|b|/2$。故 $\operatorname{tr}C^2=2a^2+2(b/2)^2$，估计方差为 $a^2/2+b^2/8$。当 $b\ne0$ 时两个输出相关；仅有输入窗的正交性不足以证明独立。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

有 $m_n\asymp n^{2\gamma/(2\gamma+1)}$，因而漏量偏差上界为 $O(\log n\,n^{-2\gamma/(2\gamma+1)})$，比带内上界 $W_n^\gamma\asymp n^{-\gamma/(2\gamma+1)}$ 低阶。带内偏差平方和方差均为 $O(n^{-2\gamma/(2\gamma+1)})$，得到相同数量级的均方误差上界。这个计算没有给最优性下界，不能将其称作已证明的极小极大率。

</div>

## 第四十七章

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

设 $\bar\varepsilon=n^{-1}\sum_t\varepsilon_t=O_p(n^{-1/2})$。交叉项为
$-\bar\varepsilon n^{-1}\sum_{t=h+1}^n(\varepsilon_t+\varepsilon_{t-h})$，
其中两个部分和各等于全和减去固定数目的端项，各除以 $n$ 后均为 $O_p(n^{-1/2})$。常数项为 $(1-h/n)\bar\varepsilon^2=O_p(n^{-1})$。相加得所求；固定有限个 $h$ 时可以同时成立。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

$A_h$ 在 $|i-j|=h$ 的位置取 $1/2$，共有 $2(n-h)$ 个。$\operatorname{tr}(A_hA_g)=\sum_{i,j}(A_h)_{ij}(A_g)_{ij}$，异滞后支撑不重合得零，同滞后为 $(n-h)/2$。由（47.2），
$$
 EQ_{\mathrm{BP}}=\sum_{h=1}^m\frac{n-h}{n+2}
 =\frac{mn-m(m+1)/2}{n+2},
 \qquad EQ_{\mathrm{LB}}=m.
$$
两者在固定 $m$ 的大样本中趋同，但 BP 的有限样本期望严格小于 $m$。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

中心化后方向在 $\mathbf1^\perp$ 的单位球面均匀，维数 $n-1$，故二次型均值为 $\operatorname{tr}(PA_hP)/(n-1)$。利用 $P^2=P$ 及迹循环，
$\operatorname{tr}(PA_hP)=\operatorname{tr}(A_h)-\mathbf1^\top A_h\mathbf1/n=-(n-h)/n$。所以期望为 $-(n-h)/[n(n-1)]$。这不是命题 47.2 中无中心化的零均值情形。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

对所用的中心化或未中心化观测向量 $x$，由 Cauchy–Schwarz，
$|\sum_{t=h+1}^n x_t x_{t-h}|\le(\sum_{t=h+1}^n x_t^2)^{1/2}(\sum_{t=h+1}^n x_{t-h}^2)^{1/2}\le\sum_{t=1}^n x_t^2$。于是固定 $n>m$ 的统计量至多 $n(n+2)\sum_{h=1}^m1/(n-h)$，而正自由度卡方分布无有限上界。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

相邻噪声平方的乘积期望为 $E\xi_t^2 E\xi_{t-1}^4 E\xi_{t-2}^2=3$，高于两个平方期望的乘积一，因此这两个噪声不独立。非零滞后的普通积还带有只出现一次的中心因子，期望为零。不相关并没有控制积的二阶矩；第一滞后的积方差正是 $\operatorname{Var}(\varepsilon_t\varepsilon_{t-1})=3$，所以归一化后仍多出这一倍数。

</div>

## 第四十八章

<div data-mb-solution="ch48-ex01-answer" data-mb-for="ch48-ex01">

若 $w\perp v$，则 $vv^\top w=0$，协方差将 $w$ 送回自己。单位拟合方向 $v/\|v\|$ 则有方差 $1-(1-\phi^2)\|v\|^2=\phi^{2m}$。负 $\phi$ 使方向的各个非零坐标交替改变符号，正 $\phi$ 则同号；用相同 $|\phi|$ 时范数及特征值完全相同。

</div>

<div data-mb-solution="ch48-ex02-answer" data-mb-for="ch48-ex02">

$v=(1,1/2)^\top$，所以矩阵为
$$
 \begin{pmatrix}1/4&-3/8\\-3/8&13/16\end{pmatrix}.
$$
其两个特征值是 $1$ 与 $(1/2)^4=1/16$。于是联合统计量的极限均值 $17/16$，高于简单 $\chi_1^2$ 的均值一，差来自未被完全消去的拟合方向。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

$\phi=0$ 时 $v=e_1$，式（48.1）的协方差矩阵是 $\operatorname{diag}(0,1,\ldots,1)$。第一滞后在 $\sqrt n$ 尺度趋零，其余组成独立标准正态极限；联合统计量是 $\chi_{m-1}^2$。若参数已知且不拟合，残差直接等于 $\varepsilon_t$，没有从每个滞后中减去估计误差的项，故恢复第 47 章的 $\chi_m^2$。

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

期望是 $(m-1)+\phi^{2m}$，方差是 $2(m-1)+2\phi^{4m}$，由独立卡方的均值、方差和缩放直接计算。弱收敛只保证对有界连续函数的期望收敛；一阶与二阶矩对应的函数无界。除非另外证明足够的均匀可积性或定量尾界，不能据此宣称样本矩依同一公式收敛。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

在同一概率空间上 $U+c_n V\to U+cV$ 几乎必然。$m\ge2$ 时，$U$ 在正轴有处处正的密度，卷积后分布函数在正轴连续且严格增（$c=0$ 时仍由 $U$ 保证）。用真实分位数的左右任两点夹住水平，弱收敛使充分大的 $n$ 的分位数也落在其间，所以分位数收敛。把估计权重代入得阈值依概率收敛，联合统计量的连续极限允许使用该阈值。$m=1,c=0$ 时 $U=0$、$Q(0)=0$，临界点正是全部概率聚集之处；即使阈值趋零，也无法靠弱收敛断定两件趋零的量之间比较的概率。

</div>


## 第四十九章

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

$n=9$ 只有零频一个单实坐标，其余 8 个格点为 4 个共轭对；自由度是 $1+4\cdot2=9$。$n=10$ 有零频和 Nyquist 两个单实坐标，其余 8 个格点也是 4 对；自由度为 $2+4\cdot2=10$。共轭对的二自由度来自同一正频的余弦和正弦，不是两个独立周期图。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

$h=2$ 时绕环引入 $r-s=-3$ 的对角线，元素数为 2，$r-s=2$ 的对角线已经属于 $T_n$。$h=5$ 时仅有 $r-s=0$，元素数为 5。$h=7$ 时有 $r-s=2,-3$，元素数各为 3、2，合计 5；两条对角线对应的是各自不同的绕环次数。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

固定谱的协方差系数只有 $\gamma(0)=v$ 非零，故两个矩阵都是 $vI$。Parseval 给 $\sum_j I_n(\omega_j)=\sum_{t=1}^n x_t^2$；两种负对数似然都是 $\tfrac n2\log v+\tfrac1{2v}\sum x_t^2$（扣除相同常数）。这是对每个数据向量的代数等式，单个周期图可以离 $v$ 很远。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

真实第一差分能量为 $1-\phi^2=3/4$，循环第一差分能量为 $(1-\phi)^2=1/4$，给负对数似然差 $-1/4$。归一化差为 $-\log(31/32)+\tfrac12\log(3/4)$，故总差是这三项之和。内部差分在两边恰好相消，改变中间数据不会改变这一差值。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

非零的绕环项只能由 $1\le|h|\le q$ 进入 $|r-s|\ge n-q$ 的两片角区：非零行只可能是前 $q$ 行和后 $q$ 行，故秩至多 $2q$。矩阵差在时间坐标的非零行受限，不等于在 Fourier 坐标只涉及少数坐标；变换过去后，角块的一行或一列通常扩散到全部频率上。

</div>

## 第五十章

<div data-mb-solution="ch50-ex01-answer" data-mb-for="ch50-ex01">

$\ell_W=\frac n2\log\theta+\frac1{2\theta}\sum_j I_n(\omega_j)$，故 $\widehat\theta_n=n^{-1}\sum_j I_n(\omega_j)=n^{-1}\sum_t X_t^2$，除全零外为正的唯一最小点。$w=1/\theta$，所以 $\mathcal I=1/(2\theta^2)$，渐近方差为 $2\theta^2$。另一方面 $X_t^2/\theta$ 独立服从 $\chi_1^2$，直接中心极限定理也给相同方差。

</div>

<div data-mb-solution="ch50-ex02-answer" data-mb-for="ch50-ex02">

展开对数得 $\log f=\eta+2\sum_{j\ge1}\phi^j\cos(j\omega)/j$；微分得到 $w_\phi=2\sum_{j\ge1}\phi^{j-1}\cos(j\omega)$，$w_\eta=1$。每个余弦的积分为零，故交叉项为零；不同正频余弦正交，平方积分都是 $1/2$。于是 $\mathcal I_{\phi\phi}=\sum_{j\ge1}\phi^{2j-2}=1/(1-\phi^2)$、$\mathcal I_{\eta\eta}=1/2$。

</div>

<div data-mb-solution="ch50-ex03-answer" data-mb-for="ch50-ex03">

不同 $\theta$ 的立方不同，且 $\cos\omega$ 不在几乎处处为零，故谱可识别。但 $w_\theta=3\theta^2\cos\omega$ 在真值处全零，$\mathcal I_\theta=0$。改用 $\eta$ 后，谱信息是 $\tfrac12\int\cos^2\omega\,dm=1/4$，故 $\sqrt n\,\widehat\eta_n\Rightarrow N(0,4)$。因为立方为双射，最小化结果对应 $n^{1/6}\widehat\theta_n=(\sqrt n\,\widehat\eta_n)^{1/3}$，极限是 $N(0,4)$ 变量的实立方根，不是正态。

</div>

<div data-mb-solution="ch50-ex04-answer" data-mb-for="ch50-ex04">

方向得分的期望恰为 $-\tfrac12\operatorname{tr}[D_{n,a}(T_0-C_0)]$，因为 $\operatorname{tr}(D_{n,a}C_0)=\sum_j a^\mathsf{T}w(\omega_j)$。头尾处理不同可能使这个迹非零，但 $\|D_{n,a}\|_{\mathrm{op}}$ 一致有界，且 $\|T_0-C_0\|_*=O(1)$，所以得分期望除 $\sqrt n$ 后趋零。

</div>

<div data-mb-solution="ch50-ex05-answer" data-mb-for="ch50-ex05">

$\min(n,|h|)/n\le1$ 且逐个 $h$ 趋零，第一式用支配收敛。又有 $\min(n,|h|)/\sqrt n\le\sqrt{|h|}$，且对固定 $h$ 也趋零，给第二式。第一式让目标和 Hessian 的归一化迹替换仍无误差，已足以保证定理 50.1；定理 50.2 另要求真值处的得分期望除 $\sqrt n$ 后消失，第二式刚好让这步成立。所有其他假设照旧。

</div>
