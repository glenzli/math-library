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
