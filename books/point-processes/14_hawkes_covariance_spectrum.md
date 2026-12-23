# 第十四章　一串跟随的到达怎样改写波动频谱

两台读数钟也许每小时都平均响十次，一台的响声相互独立，另一台的响声常常接成几串。若只比较平均到达率，这两个钟没有差别；但把信号分成交替的快慢变化，会发现后者在某些尺度上有更多波动。上章建好了由背景点和后继组成的模型，本章不去猜哪一次到达是谁引起的，而是对整簇相加之后的波动求期望。这样既能读出一份频率表示，也能把同一个点与别的点对对方差的贡献分开。

## 14.1 整簇的和可以同时用在两个测试函数上

沿用[第十三章](13_subcritical_hawkes_clusters.md)的平稳线性 Hawkes 构造：背景强度 $\nu>0$，非负延迟核 $g$（在负时刻延拓为零），$m=\int_0^\infty g(u)\,du<1$。令 $\mathcal C$ 为根在 $0$ 的独立整簇，其中包含 $0$，$J=|\mathcal C|$。平均事件强度 $\bar\lambda=\nu/(1-m)$。用逐代截断的泊松分枝递推（见练习 13.2），$\mathbb E J=1/(1-m)$，$\mathbb E J^2=(1-m)^{-3}<\infty$。后一条件让我们可以用平方可积积分处理两次读数。

令 $f,h$ 有界并有紧支撑，可取复值；记
$$
X_f=\int f(t)\,[N(dt)-\bar\lambda\,dt],\qquad
F_{\mathcal C}(s)=\sum_{u\in\mathcal C}f(s+u),
$$
相应的 $H_{\mathcal C}$ 用 $h$ 定义。给定一个整簇，平移保持 $L^2$ 范数，故 $\|F_{\mathcal C}\|_2\le J\|f\|_2$，而 $L^1$ 范数也同样可控。将每个簇看作根上的独立标记，中心化后的 $X_f$ 是在强度 $\nu\,ds\,\mathbb P_{\mathcal C}(dC)$ 上的补偿泊松积分。由[第三章的方差公式](03_campbell_integral_variance.md)对两个函数极化（或先对简单函数展开），
$$
\mathbb E[X_f\overline{X_h}]
=\nu\int_{\mathbb R}\mathbb E[F_{\mathcal C}(s)\overline{H_{\mathcal C}(s)}]\,ds .
\tag{14.1}
$$
积分绝对可积，因为其绝对积分的期望至多 $\mathbb E J^2\|f\|_2\|h\|_2$。不同簇的项在补偿后相消，留下的是一整个簇的乘积，不是只把直接后继的簇内项相加。

## 14.2 复振幅仍服从同一棵分枝树

采用 $\widehat f(\omega)=\int e^{-i\omega t}f(t)\,dt$，反变换使用 $1/(2\pi)$。令
$$
Z(\omega)=\sum_{u\in\mathcal C}e^{i\omega u}.
$$
整簇平移函数的 Fourier 变换是 $\widehat F_{\mathcal C}(\omega)=\widehat f(\omega)Z(\omega)$，符号为正是因为原函数写的是 $f(s+u)$。记 $q(\omega)=\int_0^\infty e^{i\omega u}g(u)\,du=\overline{\widehat g(\omega)}$。由子簇独立，若直接后继延迟为 $(T_j)$，则
$$
Z(\omega)\ \overset{d}=\ 1+\sum_j e^{i\omega T_j}Z_j(\omega),
$$
其中 $Z_j$ 独立同分布，且与直接后继的泊松记录独立。

**定理 14.1（平稳协方差频谱）。** 对上述测试函数，
$$
\mathbb E[X_f\overline{X_h}]
=\frac{1}{2\pi}\int_\mathbb R\widehat f(\omega)\overline{\widehat h(\omega)}
\,S(\omega)\,d\omega,\qquad
S(\omega)=\frac{\bar\lambda}{|1-\widehat g(\omega)|^2}.
\tag{14.2}
$$

**证明。** $|Z|\le J$，故均值和二阶矩均存在。由泊松求和的期望公式，
$$
\mathbb EZ=1+q(\omega)\mathbb EZ,\qquad
\mathbb EZ=\frac{1}{1-q(\omega)} ,
$$
因为 $|q(\omega)|\le m<1$。复变量的方差定义为 $\operatorname{Var}(Z)=\mathbb E|Z-\mathbb EZ|^2$。对直接后继的独立标记泊松和，方差等于对应标记平方模的积分，因而 $\operatorname{Var}(Z)=m\mathbb E|Z|^2$。这里每个单位模的因子 $e^{i\omega T_j}$ 在平方模中消失，但它在均值里保留。所以
$$
\mathbb E|Z|^2=|\mathbb EZ|^2+\operatorname{Var}(Z)
=\frac{1}{(1-m)|1-q(\omega)|^2}.
$$
现在对式（14.1）应用 Plancherel 定理，再在簇与频率之间换序，由 $\mathbb E|Z|^2\le\mathbb E J^2$ 与 $\widehat f\overline{\widehat h}$ 的绝对可积性即可。乘上背景强度 $\nu$ 并利用 $|1-q|=|1-\widehat g|$ 就得到式（14.2）。 $\square$

$S$ 是中心化后的协方差谱密度，不包含均值在频率零处造成的平方项；它却保留了**同一个点**对协方差的贡献。没有后继时 $g=0$，谱平坦为 $\nu$。一般 $\widehat g(0)=m$ 给 $S(0)=\nu/(1-m)^3$，所对应的长窗口方差在[下一章](15_hawkes_count_fluctuations.md)直接从时间轴证明。谱公式的经典来源见 [Hawkes 的原始论文](https://doi.org/10.1093/biomet/58.1.83)。

## 14.3 指数记忆把频谱变成可读的时间差

**例 14.2。** 若 $g(t)=a e^{-\beta t}\mathbf1_{\{t>0\}}$、$0<a<\beta$，则 $\widehat g(\omega)=a/(\beta+i\omega)$。令 $c=\beta-a>0$，从式（14.2）得到
$$
S(\omega)=\bar\lambda\frac{\beta^2+\omega^2}{c^2+\omega^2}
=\bar\lambda+\frac{\bar\lambda a(2\beta-a)}{c^2+\omega^2}.
$$
对差值坐标，逆变换给协方差测度
$$
\bar\lambda\,\delta_0(du)+
A e^{-c|u|}\,du,\qquad A=\frac{\bar\lambda a(2\beta-a)}{2c}.
\tag{14.3}
$$
可直接将 $e^{-c|u|}$ 在正、负半轴积分，两项相加得变换 $2c/(c^2+\omega^2)$。$\delta_0$ 对应同一点同时参与两次读数，连续项才捕捉不同时刻的关联。$1/c$ 大于直接核自己的衰减时间 $1/\beta$，因为隔了几代的后续读数仍能增加关联。

## 习题

<div data-mb-exercise="ch14-ex01">

**练习 14.1。** 令 $g=0$，用单点簇重新求 $S(\omega)$ 和 $\mathbb E X_fX_h$（实值测试函数）。说明不相交窗口的计数为何没有协方差。

</div>

<div data-mb-exercise="ch14-ex02">

**练习 14.2。** 设 $g(t)=m\beta e^{-\beta t}\mathbf1_{\{t>0\}}$，固定 $0<m<1$、$\nu>0$。比较改变 $\beta$ 时的平均强度、零频谱值和协方差连续项的衰减时间，说明哪些量不变。

</div>

<div data-mb-exercise="ch14-ex03">

**练习 14.3。** 一个泊松簇模型的每个簇恰好包含 $0,D$ 两点，$D>0$ 固定，背景强度为 $\nu$。利用式（14.1）求协方差的差值测度与频谱。这个例子是普通泊松簇，不要求它属于 Hawkes 模型。

</div>

<div data-mb-exercise="ch14-ex04">

**练习 14.4。** 指数核中取 $a=1,\beta=2,\nu=3$。求 $\bar\lambda$、$S(0)$、高频极限，以及式（14.3）中的 $A,c$。用差值测度的总质量核对零频值。

</div>

<div data-mb-exercise="ch14-ex05">

**练习 14.5。** 令 $K\sim\mathrm{Pois}(m)$，独立标记 $Y_j$ 的平方模可积。直接用条件均值和方差证明 $\operatorname{Var}(\sum_{j=1}^KY_j)=m\mathbb E|Y_1|^2$，其中标记可以是复数。指出若仅写 $m\operatorname{Var}(Y_1)$ 会漏掉什么。

</div>
