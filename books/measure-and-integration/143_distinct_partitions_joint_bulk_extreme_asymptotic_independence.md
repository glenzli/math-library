# 第一百四十三章　分拆主体高斯波动与 Poisson 极值的联合独立极限

前几章分别证明了极端部件的 Poisson 极限和主体高度过程的高斯极限。二者的边缘收敛并不蕴含联合极限独立。本章利用截断主体的带权整数局部极限，证明有界主体线性统计与极值尾部的联合独立极限，再推广到完整高度路径。

## 143.1 参数、极端截断及线性统计

保持第140章内部鞍点参数选择 $b$、$t$，沿序列 $b\to b_0$、$t\downarrow0$，$b$ 在固定实紧区间 $I$ 内。独立 Bernoulli 变量 $\xi_j$ 的成功率为 $p_j=p_b(tj)$，其中 $p_b(x)=(1+e^{x-b})^{-1}$，$q_b=p_b(1-p_b)$；$E_t=\{K=k,X=n\}$ 固定两个整数和，目标相对于 Gibbs 均值的缩放差趋零。令

$$
\ell_t=\log(1/t)+b,\qquad y_j=tj-\ell_t,\qquad
R_t=\lfloor(\ell_t+a)/t\rfloor
$$

其中 $a$ 为固定实数。记 $\mathcal T_t=(\xi_j)_{j>R_t}$ 为尾部配置，主体为 $j\le R_t$，下标 $>,\le$ 分别代表这两部分。由第137章，对于任意固定非负整数 $i$，

$$
\mathbb E K_>=O(1),\qquad
\sum_{j>R_t}(tj)^i p_j=O((1+\log(1/t))^i).
$$

此外，尾部条件分布相对于原尾部概率的密度一致有界，整个尾部的全变差距离趋于零。

取第139章所允许的有界实向量测试函数 $\psi$（局部 Riemann 可积）。定义

$$
W_t=\sqrt t\sum_j\psi(tj)(\xi_j-p_j),\qquad
W_{\le,t}=\sqrt t\sum_{j\le R_t}\psi(tj)(\xi_j-p_j).
$$

由于 $\|W_t-W_{\le,t}\|\le\sqrt t\|\psi\|_\infty(K_>+\mathbb E K_>)$，原概率及条件概率下这个差的期望均为 $O(\sqrt t)$，后者由尾部条件密度的一致上界得到。故完整主体统计和截断主体统计在高斯波动尺度下具有趋于零的误差。

## 143.2 截断主体的带权局部 Fourier 公式

记 $e(x)=(1,x)^T$，沿用第139章的矩阵

$$
\Sigma_b=\int e e^Tq_b,\qquad
B_b=\int e\psi^T q_b,\qquad C_b^\psi=\int\psi\psi^Tq_b,\qquad
V_b=C_b^\psi-B_b^T\Sigma_b^{-1}B_b .
$$

积分区间均为 $[0,\infty)$；$\Sigma_b$ 严格正定，$V_b$ 半正定。记 $g_b(c)$ 为 $\mathcal N(0,\Sigma_b)$ 的二维密度，$c$ 为二维列向量。对任意整数目标 $(k',n')$，定义

$$
c_t(k',n')=
\begin{pmatrix}
\sqrt t(k'-\mathbb E K_\le)\\
t^{3/2}(n'-\mathbb E X_\le)
\end{pmatrix}.
$$

固定实测试频率 $u$（与 $\psi$ 同维）。以下建立对所有整数目标统一的带权局部公式：

$$
\boxed{\begin{aligned}
&t^{-2}\mathbb E[e^{iu^TW_{\le,t}}1_{\{K_\le=k',X_\le=n'\}}]\\
&\quad =
g_b(c_t)\exp\left(iu^TB_b^T\Sigma_b^{-1}c_t-\tfrac12u^TV_bu\right)+o(1).
\end{aligned}}
$$

证明如下。首先，截断后联合归一化随机向量的协方差矩阵仍趋于第139章的块矩阵 $\Gamma_b$：尾部对其各项的绝对贡献至多 $C t\sum_{j>R_t}(1+tj)^2p_j=o(1)$。上述三阶矩和估计 $O(\sqrt t)$ 和对数展开误差截断后仍然成立。因此固定中心频率 $v,u$ 时，截断联合特征函数与 $\exp[-(v,u)^T\Gamma_b(v,u)/2]$ 的差趋0。

其次，主体含 $1\le j\le \lfloor1/t\rfloor$ 的全部变量。第139章正弦平方扰动下界仍适用：额外权 $e^{i\sqrt t u^T\psi(tj)}$ 造成的模长变化可由原指数衰减系数减半及乘上固定常数的估计控制。于是低频窗口 $\theta=\sqrt t v_1,\varphi=t^{3/2}v_2$ 的包络为 $C_u e^{-c|v|^2}$，高频区域换元后的总积分至多 $C_u t^{-2}e^{-c/t}$，趋零。目标 $(k',n')$ 只在 Fourier 反演中贡献模为1的相位。故由支配收敛与高频尾估计，截断反演在缩放频率 $v$ 的 $L^1$ 误差趋零，此误差对所有整数目标一致。

最后计算高斯 Fourier 反演积分。令 $c=c_t$，将积分变量作实平移 $w=v+\Sigma_b^{-1}B_bu$，平方部分分解为 $w^T\Sigma_b w+u^TV_bu$，相位 $e^{-iv^Tc}$ 分解为 $e^{-iw^Tc}e^{iu^TB_b^T\Sigma_b^{-1}c}$。剩余的二维高斯反演即 $g_b(c)$，得到上式。整个截断局部公式还可对紧 $b$ 区间一致成立（任取移动参数序列，截断阈值虽为整数跳变，仍具有一致的中心展开和支配界，因此用序列判别法即可）：各矩积分及三阶误差已在第139章一致估计，截断尾误差也在紧区间上一致，高斯包络统一。该估计仅针对固定的 $u$，并未证明关于所有测试频率的一致性。

## 143.3 尾部有界可测测试与主体特征函数的因子化

取任意关于尾部配置可测的复值测试函数 $F_t=F_t(\mathcal T_t)$，允许依赖 $t$，要求 $|F_t|\le1$。给定尾部后，主体的两个和必须等于 $(k-K_>,n-X_>)$，原概率测度下主体与尾部相互独立。定义随机偏移

$$
c_t^*=
\begin{pmatrix}
\sqrt t(k-\mathbb EK)+\sqrt t(\mathbb E K_>-K_>)\\
t^{3/2}(n-\mathbb EX)+t^{3/2}(\mathbb E X_>-X_>)
\end{pmatrix}.
$$

由第137章尾部扰动矩及目标内点条件，$c_t^*\to0$ 依原概率成立。记 $D_t=\mathbb P(E_t)$，第135章给 $t^{-2}D_t=g_b(0)+o(1)$，且有统一正下界。将第2节公式应用于随机目标（其误差原本对所有整数目标统一），再除以 $D_t/t^2$，得到

$$
\begin{aligned}
\mathbb E[e^{iu^TW_{\le,t}} F_t\mid E_t]
&=\mathbb E\left[F_t
\frac{g_b(c_t^*)e^{iu^TB_b^T\Sigma_b^{-1}c_t^*-\frac12u^TV_bu}}
{D_t/t^2}\right]+o(1).
\end{aligned}
$$

右端的随机乘子一致有界，且依概率趋 $\exp(-u^TV_{b_0}u/2)$，因此在 $L^1$ 中也收敛于所示常数。误差与具体 $F_t$ 无关，因为测试函数模长至多1。由第1节对完整主体与截断主体之差的估计，得到更强的结论

$$
\boxed{\sup_{F_t:\,|F_t|\le1}
\left|\mathbb E[e^{iu^TW_t}F_t\mid E_t]
-e^{-u^TV_{b_0}u/2}\,\mathbb E F_t\right|\to0.}
$$

此处右端尾部期望是原 Gibbs 概率下的期望。由第137章尾部全变差收敛（模长不超过1的复可测函数期望差至多2倍全变差距离），也可把它换为条件尾部期望。该式给出对全部模长至多1的尾部测试函数一致的因子化，但仅在主体 Fourier 频率固定时成立，并没有断言完整主体变量的联合分布在全变差意义下接近高斯与尾部的乘积。

## 143.4 主体统计与极端顺序统计量的联合极限

由第138章，对任意固定正整数 $r$，前 $r$ 个归一化位置 $(Y_{t,1},\ldots,Y_{t,r})$ 趋于 $(Y_1,\ldots,Y_r)$，其中 $Y_i$ 是强度 $e^{-y}dy$ 的 Poisson 点过程从大到小的原子。对固定左截断点 $a$，可以只从 $\mathcal T_t$ 的极端尾部计算前 $r$ 个位置，不足 $r$ 个时以 $a$ 填补；所得截断向量记 $Y_t^{(a)}$。它等于对原向量逐坐标取与 $a$ 的最大值（充分小 $t$ 时 $-\ell_t<a$）。选 $F_t=\exp(iv^TY_t^{(a)})$，因子化公式和第138章弱极限给

$$
(W_t,Y_t^{(a)})\mid E_t
\ \xrightarrow{\ d\ }\ (W,Y^{(a)}),
$$

其中 $W\sim\mathcal N(0,V_{b_0})$ 独立于极值向量 $Y$，而 $Y^{(a)}$ 为逐坐标截断极限。这里通过联合特征函数的乘积及 Lévy 连续性定理获得结论。

去掉截断时，两向量仅在 $Y_{t,r}<a$ 时可能不同。由第138章连续分布函数收敛，

$$
\limsup_{t\downarrow0}\mathbb P(Y_{t,r}<a\mid E_t)
\le e^{-e^{-a}}\sum_{j=0}^{r-1}e^{-ja}/j!,
$$

当 $a\to-\infty$ 时趋零。极限向量的左尾概率亦趋于零。对联合特征函数测试，截断误差不超过相应概率的两倍，先取 $t\to0$、再令 $a\to-\infty$，即得

$$
\boxed{(W_t,Y_{t,1},\ldots,Y_{t,r})\mid E_t
\ \xrightarrow{\ d\ }\ (W,Y_1,\ldots,Y_r),}
$$

且 $W$ 与整个有限极值向量独立。类似地，若尾部测试取有限组不交区间计数的联合特征函数，得到主体向量与该有限组 Poisson 计数的独立极限。

## 143.5 高度路径与极端向量的联合弱收敛

第142章已证明条件连续高度波动 $\widetilde Z_t$ 在 $\mathcal X=C_0([0,\infty))\cap L^1$（一致范数与 $L^1$ 范数之和）中紧且弱收敛于投影高斯桥 $Z_{b_0}$。第138章给有限极值向量紧，因此两者联合概率律在乘积空间 $\mathcal X\times\mathbb R^r$ 中紧：取各自高概率紧集，其乘积仍紧，联合落在乘积外的概率至多两个边缘误差之和。

对任意有限组固定点 $x_i$，用阈值测试 $\psi_i(x)=1_{\{x>x_i\}}$，其对应 $W_t$ 是离散中心高度的缩放波动。第141章已证明插值及连续中心误差趋零，故第4节给这些点值和极值向量的联合独立极限。任意联合弱聚点与 $(Z_{b_0},Y)$ 的独立乘积律在所有这些有限点值和极值坐标上相同。第142章证明 $\mathcal X$ 的 Borel 代数由非负有理点值生成；加上极值向量的欧氏坐标即可生成乘积 Borel 代数。因此联合弱聚点只能是独立乘积律，整个序列联合收敛：

$$
\boxed{(\widetilde Z_t,Y_{t,1},\ldots,Y_{t,r})\mid E_t
\ \xrightarrow{\ d\ }\ (Z_{b_0},Y_1,\ldots,Y_r)
\quad\text{在 }\mathcal X\times\mathbb R^r.}
$$

极限高度路径与这 $r$ 个极值独立，但路径中的高度波动仍具有由起始高度及面积约束决定的投影协方差结构。这里不涉及随 $t$ 增长的极值数目；独立性来自截断主体的带权局部极限与尾部因子化。

## 143.6 习题

<div data-mb-exercise="ch143-ex01">

证明截断尾部对中心化有界线性统计的条件 $L^1$ 误差为 $O(\sqrt t)$，以及对缩放协方差的影响趋零。

</div>

<div data-mb-exercise="ch143-ex02">

证明截断主体的带权二维 Fourier 局部公式，说明对所有整数目标统一的原因，并完成高斯平移积分。

</div>

<div data-mb-exercise="ch143-ex03">

由随机尾部目标和带权公式证明对任意有界尾部测试的统一因子化，并说明右端可以采用条件尾部期望。

</div>

<div data-mb-exercise="ch143-ex04">

利用左截断极值向量和特征函数证明完整主体向量与前若干极值联合收敛为独立极限。

</div>

<div data-mb-exercise="ch143-ex05">

将联合有限维极限升级为 $\mathcal X\times\mathbb R^r$ 的完整联合弱极限，说明独立性如何由可数点值传递到整个路径。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十三章)
