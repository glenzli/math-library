# 第八章　处、高度与域迹

整数 $35$ 在通常绝对值下的对数大小为 $\log_2 35$，在 $5$ 进与 $7$ 进绝对值
下的对数分别为 $-\log_2 5$ 与 $-\log_2 7$。和恰为零。数域中的比较也是这样
在各处记账，但要按局部次数加权。此外，还需要**域迹**把各嵌入上的张量收回
有理数，以便把整除误差和实范数误差放进同一个等式。

## 8.1 绝对值的约定

设 $K$ 是数域，$r=[K:\mathbb Q]$，$v$ 是 $K$ 的一个处。令 $v_0$ 为其在
$\mathbb Q$ 下的处，$K_v$ 为完成。取

$$
n_v=[K_v:\mathbb Q_{v_0}]/r .
$$

实处取通常绝对值，复处取复数模而把局部次数 $2$ 放在权中。有限处 $v$
对应 $\mathcal O_K$ 的一个素理想 $\mathfrak p$，在有理素数 $p$ 上方。
将加性赋值规范为 $\operatorname{ord}_{\mathfrak p}(\mathfrak p)=1$，
令 $e_v=\operatorname{ord}_{\mathfrak p}(p)$，
$f_v=[\mathcal O_K/\mathfrak p:\mathbb F_p]$。于是

$$
|x|_v=p^{-\operatorname{ord}_{\mathfrak p}(x)/e_v},\qquad
[K_v:\mathbb Q_p]=e_v f_v.
$$

对非零 $x\in K$，有限处几乎处处有 $|x|_v=1$，由主分式理想 $(x)$ 的有限
素理想分解得出。一个有限处的绝对值满足
$|x+y|_v\le\max(|x|_v,|y|_v)$。下列高度和迹估计都使用这一规范。

**命题 8.1（乘积公式）。** 对 $x\in K^\times$，
$\sum_v n_v\log_2|x|_v=0$。

**证明。** 无限处的和是 $r^{-1}\log_2|N_{K/\mathbb Q}x|$，因为复共轭嵌入
具有相同模。有限处的和为
$-r^{-1}\sum_{\mathfrak p}\operatorname{ord}_{\mathfrak p}(x)
\log_2\mathrm N\mathfrak p$。主分式理想的绝对范数是
$|N_{K/\mathbb Q}x|$。整数 $x$ 时由乘以 $x$ 在整数格上的指标可见，分式
情形用两个整数的商。两部分之和为零。证毕。

## 8.2 系数范数与高度

对非零坐标数组 $T=(t_i)$，在无限处令 $F_v(T)=(\sum_i|t_i|_v^2)^{1/2}$，
在有限处令 $F_v(T)=\max_i|t_i|_v$。定义

$$
h_F(T)=\sum_v n_v\log_2 F_v(T).
$$

有限处几乎处处 $F_v(T)=1$。固定任一个非零系数 $c$，有 $F_v(T)\ge|c|_v$，
所以由乘积公式 $h_F(T)\ge0$。改乘非零标量不会改变 $h_F$，因为每个范数的
对数增加 $\log_2|c|_v$，总和为零。各处的范数在张量积下相乘，无限处是平方
和分离，有限处是最大值分离。因此 $h_F(T\otimes U)=h_F(T)+h_F(U)$。
若所用版本在无限处也取最大范数，得到通常的绝对对数射影高度 $h_\infty$。
当一个数组有 $m$ 个条目时，两者满足
$h_\infty(T)\le h_F(T)\le h_\infty(T)+\tfrac12\log_2 m$。

例如 $K=\mathbb Q$，$T=(6,35)$。有限处最大范数全是 $1$，
故 $h_\infty(T)=\log_2 35$，而 $h_F(T)=\frac12\log_2(6^2+35^2)$。
若乘上 $1/35$，无限处的最大范数变为 $1$，对应的两份有限处高度改为
$\log_2 5+\log_2 7$。总和保持。

估计系数时经常需要保留固定的代表而不是把它缩放掉。对有限数组 $a$（允许全零），
定义

$$
h_v(a)=\log_2\max(1,\max_i|a_i|_v),\qquad
\operatorname{size}(a)=\max_{v\mid\infty}h_v(a)+\sum_{v\nmid\infty}n_v h_v(a).
$$

有限项是共同分母理想
$\mathfrak a=\{u\in\mathcal O_K:u a_i\in\mathcal O_K\ \forall i\}$ 的
$r^{-1}\log_2\mathrm N\mathfrak a$。在 $v$ 处的理想指数是
$\max(0,\max_i(-\operatorname{ord}_{\mathfrak p}a_i))$。
两个系数表相乘时，各部分大小可相加作为上界。求有 $m$ 项的和，无限处额外付
$\log_2m$。有限处由超度量不等式取最大即可。在同一组输入参数上求值次数 $D$
且系数绝对值总和至多 $M$ 的整数多项式族，其共同大小至多
$D\operatorname{size}(a)+\log_2\max(1,M)$。

## 8.3 一个同时满足局部条件的乘数

数域中的域迹在特征零下为

$$
\operatorname{Tr}_{K/\mathbb Q}x
=\sum_{\sigma:K\hookrightarrow\mathbb C}\sigma(x).
$$

若 $x\in m\mathcal O_K$，$m$ 为正整数，则其迹在 $m\mathbb Z$。理由是代数
整数的共轭仍是代数整数，它们的和是有理代数整数，因而为整数。对张量逐项使用
该结论。要让某个嵌入的贡献接近预定值，同时使迹可被 $m$ 整除，需要同时在
无限处和有限处选择一个乘数。

**定理 8.2（局部球的覆盖）。** 在每个有限处给定半径在值群内的闭球，在无限处
给定任意正半径闭球。半径写为 $2^{r_v}$，在几乎所有有限处球为 $\mathcal O_v$。
若

$$
\sum_v n_vr_v\ge\log_2\bigl(r|\operatorname{disc}K|^{1/r}\bigr),
$$

则存在 $x\in K$ 同时落在所有这些球中。

**证明。** 清分母后对有限个素理想幂使用中国剩余定理。每个球的中心在其局部
完成中，可先对有限阶剩余环选择同余代表，因为
$\mathcal O_K/\mathfrak p^a\simeq\mathcal O_v/\mathfrak p^a\mathcal O_v$。
恢复分母后，所有有限条件在 $K$ 中给一个分式理想 $\mathfrak b$ 的仿射陪集。
其范数由半径决定，$\mathrm N\mathfrak b=2^{-r\sum_{v\nmid\infty}n_vr_v}$。
从无限处中心扣除陪集代表，把问题转成在 $\mathfrak b$ 格中逼近一个向量。

在实 Minkowski 空间把复坐标的实部、虚部各乘 $\sqrt2$。令 $D$ 在每个无限
坐标乘权 $2^{r_v}$，复处重复两次。设 $L=D^{-1}\mathfrak b$ 的嵌入格。
欧氏配对相对于域迹配对在复坐标只差一个共轭，因此原格的对偶是
$\mathfrak b^{-1}\mathfrak D_K^{-1}$ 的相应嵌入。$\mathfrak D_K$ 是不同理想，
即 $\{y:\operatorname{Tr}(y\mathcal O_K)\subseteq\mathbb Z\}^{-1}$。
缩放后对偶乘 $D$。该理想内非零元素的范数绝对值至少为
$(\mathrm N\mathfrak b\,|\operatorname{disc}K|)^{-1}$，因为它所生成的主理想
包含在该理想中。对 $r$ 个嵌入的平方模用算术平均与几何平均不等式，给

$$
\lambda_1(L^*)\ge \sqrt r\,
\frac{2^{\sum_{v\mid\infty}n_vr_v}}
     {(\mathrm N\mathfrak b\,|\operatorname{disc}K|)^{1/r}}
=\sqrt r\,\frac{2^{\sum_v n_vr_v}}{|\operatorname{disc}K|^{1/r}}
\ge r^{3/2}.
$$

用 Banaszczyk 的欧氏格传递不等式
$\mu(L)\lambda_1(L^*)\le r/2$，覆盖半径 $\mu(L)\le1$。
故有格点距缩放后的中心至多 $1$。恢复尺度，每个实坐标及每个复坐标对都在其
指定半径内，最后加回陪集代表。证毕。

在下一章，把一个特殊处的乘数中心选为 $1$ 或 $1/2$，其余需压低的无限处中心为
零。$1/2$ 用于复处，因为域迹包含一对共轭嵌入。在具有更好张量近似的处允许较大
半径，便可用其正的对数半径抵消其他处需要的小半径。有限处规定乘数属于
$m$ 倍共同分母理想，则迹自动可被 $m$ 整除。

## 习题

<div data-mb-exercise="number-field-quadratic-unit">

**习题 8.1。** 在 $K=\mathbb Q(\sqrt2)$ 中取 $u=3+2\sqrt2$。计算它在两个
无限处的对数绝对值的关系，并证明其在有限处的绝对值全为 $1$。

</div>

<div data-mb-exercise="number-field-trace-multiple">

**习题 8.2。** 设 $U$ 的共同分母理想为 $\mathfrak a$，$\xi\in m\mathfrak a$。
证明 $\operatorname{Tr}(\xi U)$ 逐项在 $m\mathbb Z$。若 $K$ 有一个复处，
在该处让 $\xi$ 接近 $1/2$，解释对实目标张量的归一化作用。

</div>
