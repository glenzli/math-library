# 第二十二章　只记下每次响铃的时刻，频谱会记住哪些等待规律

两台设备都平均每分钟响一次。一台等多久全凭运气，另一台虽不准点，却很少连续挤着响。只看长时间的平均次数，二者完全一样；只画一小段波形，又容易把偶然的扎堆当成规律。本章从平稳时钟中的成对事件算起，保留一次响铃与自身的贡献，再把其余间隔汇总成协方差和频谱。结果会分出两种信息：很快的频率回到事件平均密度，而很慢的波动还能读出等待时间的方差。

## 22.1　以一个事件为起点，和以一个时刻为起点

设相邻事件之间的间隔独立同分布，正值间隔 $X$ 的均值为 $\mu\in(0,\infty)$。记 $\lambda=1/\mu$、$S_k=X_1+\cdots+X_k$，普通更新测度为 $U=\sum_{k\ge1}\mathcal L(S_k)$，不包含零次更新。写 $N(g)=\sum_i g(T_i)$ 表示把测试函数 $g$ 沿平稳事件列求和。若 $g$ 有界且紧支撑，事件数的二阶矩有限：对普通更新，$\mathbb P(S_k\le t)\le e^{ct}(\mathbb E e^{-cX})^k$，任取 $c>0$ 即有几何尾界；平稳版本在越过左端点的第一次事件之后重新开始，至多额外多算这一次。

**引理 22.1（从平稳时窗数成对事件）。** 对非负可测函数 $F(t,r)$，$r>0$，
$$
\mathbb E\sum_{i<j}F(T_i,T_j-T_i)
=\lambda\int_{\mathbb R}\int_{(0,\infty)}F(t,r)\,U(dr)\,dt .
\tag{22.1}
$$
单点强度是 $\mathbb E N(g)=\lambda\int g(t)\,dt$。

**证明。** 先构造以事件为原点的双向 iid 间隔列，记对应位置为 $P_i$、$P_0=0$、$X_0=P_1-P_0$。按第十三章的平稳时钟法，长度偏置当前间隔，再在该间隔内均匀移动原点；所以对任意非负事件列函数，平稳期望等于以事件为原点时先对平移 $v\in[0,X_0]$ 积分，再乘 $1/\mu$ 取期望。对固定的序号差 $k\ge1$，展开对 $i$ 的和，并令 $w=v-P_i$。在第 $i$ 项，把原来的第 $i$ 个事件当作新的第零点。重新编号的 iid 间隔列与原分布相同；积分区间 $[-P_i,X_0-P_i]$ 在新编号中就是第 $-i$ 到第 $1-i$ 个事件之间。于是
$$
\mathbb E\sum_i F(T_i,T_{i+k}-T_i)
=\lambda \mathbb E\sum_i
\int_{P_{-i}}^{P_{1-i}} F(-w,P_k-P_0)\,dw.
$$
这些积分区间依次铺满实线，因为正间隔的连续累积在两侧都趋于无穷。合并后对 $k$ 求和得到 (22.1)，各步用非负性交换顺序。去掉第二个事件，用同一重编号即得单点强度。证毕。

## 22.2　点对的协方差有一个不能漏的原子

现在假设 $X$ 有密度 $f$，令 $u(t)=\sum_{k\ge1}f^{*k}(t)$ 为 $t>0$ 上的更新密度。对实值的有界紧支撑测试函数 $g,h$，由 (22.1) 对正、负间隔各算一次，另列出 $i=j$，可写
$$
\operatorname{Cov}(N(g),N(h))
=\int_{\mathbb R}g(t)\int_{\mathbb R}h(t+r)\,C(dr)\,dt,\qquad
C(dr)=\lambda\delta_0(dr)+\lambda\bigl(u(|r|)-\lambda\bigr)\,dr .
\tag{22.2}
$$
减掉两均值的乘积产生 $-\lambda^2\,dr$，却不触及零点的原子。这个原子表示同一个事件同时进入两个计数，即使所有不同事件的相关都消失，它仍然存在。

假定 $u-\lambda\in L^1(0,\infty)$，这是这里额外的可积性条件，不能只由有限均值来代替。采用角频率 $\omega$ 和正向变换 $\int e^{-i\omega r}C(dr)$，不在正向变换中另乘 $2\pi$ 的因子。记 $\phi(\omega)=\mathbb E e^{-i\omega X}$。

**定理 22.2（平稳更新点的连续谱）。** 在上述条件下，对 $\omega\ne0$，中心化计数的协方差谱密度为
$$
S_N(\omega)=\lambda\,\frac{1-|\phi(\omega)|^2}{|1-\phi(\omega)|^2}.
\tag{22.3}
$$
若 $\sigma^2=\operatorname{Var}X<\infty$，则由连续性取到 $S_N(0)=\sigma^2/\mu^3$。当 $|\omega|\to\infty$ 时，密度趋于 $\lambda$。

**证明。** 对 $\operatorname{Re}z>0$，记 $\widehat f(z)=\mathbb E e^{-zX}$。因 $|\widehat f(z)|\le\mathbb E e^{-(\operatorname{Re}z)X}<1$，逐项卷积积分给
$$
\int_0^\infty e^{-zt}(u(t)-\lambda)\,dt
=\frac{\widehat f(z)}{1-\widehat f(z)}-\frac{\lambda}{z}.
$$
令 $z=\varepsilon+i\omega$、$\varepsilon\downarrow0$。左边以 $|u-\lambda|$ 支配；右边 $\widehat f(z)\to\phi(\omega)$，且 $\omega\ne0$ 时 $|\phi(\omega)|<1$。否则 $e^{-i\omega X}$ 几乎处处为同一个值，使 $X$ 落在可数点集上，与有密度矛盾。$\lambda/(i\omega)$ 的实部为零；取 (22.2) 的傅里叶变换便得 $\lambda(1+2\operatorname{Re}[\phi/(1-\phi)])$，通分就是 (22.3)。有限二阶矩时，$\phi=1-i\mu\omega-\mathbb E X^2\,\omega^2/2+o(\omega^2)$，可由带二阶余项的支配收敛得到。分母以 $\mu^2\omega^2$ 为首项，分子以 $\sigma^2\omega^2$ 为首项，得零频值。高频端由密度的 Riemann–Lebesgue 性质使 $\phi(\omega)\to0$。证毕。

数数也能看到同一个低频极限。对长度 $T$ 的时窗，(22.2) 给
$$
\frac{1}{T}\operatorname{Var}N((0,T])
=\int_{\mathbb R}\left(1-\frac{|r|}{T}\right)_+ C(dr)
\longrightarrow S_N(0).
$$
极限用的是协方差测度的有限总变差；没有可积性时，不应把它当作一般的更新方差公式。

## 习题

[查看本章题解](SOLUTIONS.md#第二十二章)

<div data-mb-exercise="ch22-ex01">

**练习 22.1（指数等待为何给平谱）。** 当间隔的密度是 $f(t)=r e^{-rt}$、$t>0$ 时，求 $u(t)$ 和 $C$。计算两个时窗的计数协方差如何依赖它们的交叠长度。

</div>

<div data-mb-exercise="ch22-ex02">

**练习 22.2（把一次等待拆成两段指数等待）。** 若 $X$ 是两段独立同率 $r$ 指数时间之和，从拉普拉斯变换求 $u(t)$，再求 $S_N(\omega)$ 和零频值。

</div>

<div data-mb-exercise="ch22-ex03">

**练习 22.3（把整条时钟放慢）。** 将所有等待时间乘 $c>0$，证明新谱满足 $S_{N,c}(\omega)=S_N(c\omega)/c$。对练习 22.2 的 $r=4$、$c=2$，分别算低频和高频极限。

</div>

<div data-mb-exercise="ch22-ex04">

**练习 22.4（严格准点不是更窄的连续谱）。** 间隔固定为 $a>0$，用均匀随机初相使时钟平稳。写出中心化计数的协方差测度，并说明何处失去了定理 22.2 的假设。为什么长时窗计数的方差除以时窗长度趋零？

</div>

<div data-mb-exercise="ch22-ex05">

**练习 22.5（用滑动时窗听响铃）。** 对指数等待，用 $Y(t)=N((t-h,t])-\lambda h$、$h>0$ 表示最近一段的中心化计数。计算 $Y$ 的协方差和频谱，包括 $\omega=0$ 处的值。

</div>
