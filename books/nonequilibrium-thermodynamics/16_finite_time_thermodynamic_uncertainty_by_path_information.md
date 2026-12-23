# 第十六章　路径信息与有限时间热力学不确定性界

要用有限长轨迹读出电流，平均值不够，还要知道轨迹换一次以后读数会摇动多大。近平衡时，每条边上可能来回走了许多次，净流却很小；离平衡较远时，净流和反向跳跃所带来的熵代价又不在同一个尺度。我们将构造一个小扰动，让各边净流同比放大而不移动平稳分布，再用路径似然的导数测量它能被辨认到什么程度。这给出适用于每个正时间长度的方差下界，且中间的活动度形式比常见的熵产生形式更强。

## 一、把电流和活动度写在同一条边上

设有限不可约连续时间链的每条正边都有正反向边，即 \(k_{ij}>0\) 当且仅当 \(k_{ji}>0\)。平稳分布 \(\pi_i>0\)，链以 \(\pi\) 开始。每对无向边任选一个方向，记作 \(e=(i,j)\)，令
\[
 q_e^+=\pi_i k_{ij},\qquad q_e^-=\pi_j k_{ji},\qquad
 j_e=q_e^+-q_e^-,\qquad s_e=q_e^++q_e^- .
\]
\(j_e\) 是有向平均流，\(s_e\) 是不分方向的跳跃频率。因此 \(s_e>0\) 且 \(|j_e|<s_e\)。对每条有向边取反对称记号 \(d_{ji}=-d_{ij}\)；在所选方向写作 \(d_e=d_{ij}\)。记
\[
 J_T=\sum_{0<t\leq T:\,X_t\ne X_{t-}}d_{X_{t-},X_t},
 \quad j_d=\sum_e d_e j_e,\quad
 C=\sum_e \frac{j_e^2}{s_e},\quad
 \sigma=\sum_e j_e\log\frac{q_e^+}{q_e^-}.
\]
于是 \(\mathbb E_\pi J_T=Tj_d\)。\(C\) 与 \(\sigma\) 分别以每条边的活动度和方向对数比度量净流代价，均不依赖任取的边方向。\(\sigma\) 是第八章的平稳熵产生率：改用 \(\log(k_{ij}/k_{ji})\) 只差一个状态梯度，求稳态总和时抵消。

## 二、保持平稳分布的扰动

取 \(-1<\varepsilon<1\)，设
\[
 q_{e,\varepsilon}^+=q_e^+\left(1+\varepsilon\frac{j_e}{s_e}\right),
 \qquad
 q_{e,\varepsilon}^-=q_e^-\left(1-\varepsilon\frac{j_e}{s_e}\right).
\]
各流量都为正。由 \(q_{e,\varepsilon}^+-q_{e,\varepsilon}^-=(1+\varepsilon)j_e\)，每个顶点的净流平衡保持。将扰动流量除以相应起点的原平稳概率，定义 \(k_{ij}^\varepsilon\)，则 \(\pi\) 仍是平稳分布。记 \(b_{ij}\) 为沿 \(i\to j\) 的相对速率斜率：正向 \(j_e/s_e\)，反向 \(-j_e/s_e\)。两套过程一律以同一个 \(\pi\) 开始，有
\[
 k_{ij}^\varepsilon=k_{ij}(1+\varepsilon b_{ij}),
 \qquad \mathbb E_\pi^\varepsilon J_T=(1+\varepsilon)Tj_d.
\]

**引理（路径分数及其方差）。** 设 \(\mathcal L_T(\varepsilon)\) 表示扰动链相对原链的似然比，\(S_T=\left.\partial_\varepsilon\log\mathcal L_T(\varepsilon)\right|_{\varepsilon=0}\)。则
\[
 S_T=\sum_{\text{跃迁 }i\to j} b_{ij}
      -\int_0^T\sum_{j\ne X_t}k_{X_tj}b_{X_tj}\,dt,
 \qquad \mathbb E_\pi S_T=0,\qquad \mathbb E_\pi S_T^2=TC .
\]

**证明。** 路径率乘积给出
\[
 \mathcal L_T(\varepsilon)
  =\prod_{\text{跃迁 }i\to j}(1+\varepsilon b_{ij})
     \exp\left(-\varepsilon\int_0^T\sum_{j\ne X_t}k_{X_tj}b_{X_tj}\,dt\right).
\]
在零点处，\(\log\mathcal L_T\) 的一阶导数是 \(S_T\)，二阶导数是 \(-\sum_{\text{跃迁 }i\to j} b_{ij}^2\)。可以把上述两个导数搬进期望：在 \(|\varepsilon|\le \varepsilon_0<1\) 上，每个因子夹在 \(1-\varepsilon_0\) 与 \(1+\varepsilon_0\) 之间，停留积分有确定上界，故似然及其头两阶导数由常数乘 \((1+N_T)^2(1+\varepsilon_0)^{N_T}\) 控制，\(N_T\) 是总跃迁数。用上一章的泊松时钟控制 \(N_T\)，连同多乘一个 \(|J_T|\le\max_{ij}|d_{ij}|N_T\) 仍可积。现在对 \(\mathbb E_\pi\mathcal L_T(\varepsilon)=1\) 求一、二阶导数，得到 \(\mathbb E_\pi S_T=0\) 及
\[
 \mathbb E_\pi S_T^2=\mathbb E_\pi\sum_{\text{跃迁 }i\to j}b_{ij}^2
   =T\sum_e(q_e^++q_e^-)\left(\frac{j_e}{s_e}\right)^2=TC .
\]
第二个等号用平稳边流量计算期望；离开率积分没有二阶项，却在一阶分数中不可省略。

## 三、从均值响应得到下界

**定理（有限时间电流方差界）。** 若 \(C>0\)，则对每个 \(T>0\) 有
\[
 \operatorname{Var}_\pi(J_T)\ \geq\ \frac{Tj_d^2}{C}
 \ \geq\ \frac{2Tj_d^2}{\sigma}.
\]
当 \(j_d\ne0\) 时，较弱的熵版本可写成
\[
 \frac{\operatorname{Var}_\pi(J_T)}{(\mathbb E_\pi J_T)^2}\,(T\sigma)\ \geq\ 2.
\]

**证明。** 对 \(\mathbb E_\pi^\varepsilon J_T=\mathbb E_\pi[J_T\mathcal L_T(\varepsilon)]\) 在零点求导。于是 \(Tj_d=\mathbb E_\pi[(J_T-\mathbb E_\pi J_T)S_T]\)。平方后用 Cauchy–Schwarz 和引理，得第一条界。对 \(x=j_e/s_e\in(-1,1)\)，
\[
 j_e\log(q_e^+/q_e^-)=2s_e x\operatorname{artanh}(x)\geq2s_e x^2.
\]
因为对 \(0<x<1\)，\(\operatorname{artanh}(x)=\int_0^x(1-u^2)^{-1}\,du>x\)，负半轴由奇性得到相同的乘积不等式。对边求和得 \(\sigma\ge2C>0\)，于是得到熵版本。若 \(C=0\)，所有平稳净流为零，\(\sigma=j_d=0\)，不能用这两个量作分母。

这是平稳链上的有限时间结论，不需要长时间极限。若初始分布不是 \(\pi\)，边次数及其响应不再等于时间乘常数，这个证明不能移用。可观测量也确为反对称的跳跃电流，例如加入任意停留时间不会保有同样的均值响应。原始研究可参见 Shiraishi 的[最优跳跃过程热力学不确定性关系](https://arxiv.org/abs/2106.11634)。

## 习题

<div data-mb-exercise="ch16-ex01">

让一条边的两向相对扰动斜率为 \((b_+,b_-)\)。在约束 \(q^+b_+-q^-b_-=j\) 下，求局部路径信息 \(q^+b_+^2+q^-b_-^2\) 的最小值和唯一极小点。

</div>

<div data-mb-exercise="ch16-ex02">

将单边熵产生 \(j\log(q^+/q^-)\) 展开成 \(j/s\) 的级数。写出前两个非零项，并判断什么时候 \(\sigma=2C\)。

</div>

<div data-mb-exercise="ch16-ex03">

在 \(m\ge3\) 的均匀环上，顺逆时针速率分别是 \(a,b>0\)，计每次顺跳 \(+1\)、逆跳 \(-1\)。不用倾斜谱推导 \(\operatorname{Var}_\pi(J_T)\)，并判断两种不等式何时取等。

</div>

<div data-mb-exercise="ch16-ex04">

若 \(d_{ij}=u(j)-u(i)\)，其中 \(u:E\to\mathbb R\)，证明 \(J_T\) 有确定上界且平稳均值为零。对两态链给出此类电流仍有非零方差的例子。

</div>

<div data-mb-exercise="ch16-ex05">

三角形沿同一个环向取边的正方向，三条边平稳流量分别为 \((q^+,q^-)=(3,1),(5,3),(7,5)\)。说明这些流量可由一个平稳链实现。只记录第一条边的净通过次数，给出两个方差下界。

</div>

[本章习题解答](SOLUTIONS.md#第十六章)
