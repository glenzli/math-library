# 第十一章　平均做功为正，单次测量为何仍能放出功

让一个通常处在低能级的两能级系统经历一次对换。大部分时候能量上升，但系统原来若恰在高能级，这次对换反而使它降能。因此不能从平均做功为正推出每次都做正功。本章把起点和终点各测一次能量，由这两个读数定义一个随机的功。即使中间变化不是小扰动，正向和逆向两套实验的功分布也满足一条精确的概率关系；简并能级和零跃迁概率不需要另作近似。

## 11.1 两次测量定义的概率

设有限维系统起点和终点的 Hamiltonian 分别为
$$
H_0=\sum_i E_i P_i,\qquad H_1=\sum_j E'_j Q_j.
$$
各 $P_i,Q_j$ 是对应不同能值的投影，允许秩大于一。正向实验从 $\rho_0=e^{-\beta H_0}/Z_0$ 出发，其中 $\beta>0$、$Z_0=\operatorname{Tr}(e^{-\beta H_0})$。先测量 $H_0$，测得 $E_i$ 后未归一化的状态为 $P_i\rho_0 P_i$；演化按酉矩阵 $U$，随后测量 $H_1$。这定义联合分布
$$
p_{\mathrm F}(i,j)=\frac{e^{-\beta E_i}}{Z_0}\,G_{ij},
\qquad G_{ij}=\operatorname{Tr}(Q_j U P_i U^*),\qquad
W=E'_j-E_i. \tag{11.1}
$$
$G_{ij}\ge0$，因为它是 $Q_jUP_i$ 的 Hilbert–Schmidt 范数平方；其行和为 $\operatorname{rank}P_i$，列和为 $\operatorname{rank}Q_j$，由两组投影和为恒等式可见。这样写已经包含能级简并带来的计数。

逆向实验从 $\rho_1=e^{-\beta H_1}/Z_1$ 出发，先测 $H_1$，再施加 $U^*$，最后测 $H_0$。由迹循环性，逆向联合分布 $p_{\mathrm R}(j,i)=Z_1^{-1}e^{-\beta E'_j}G_{ij}$，逆向功 $W_{\mathrm R}=E_i-E'_j$。这里的逆向是明确指定的代数实验；如果要识别某个具体设备的时间反演是否实现了这个实验，还须检查该设备的动力学，不能仅凭交换起点与终点判断。

记 $\mathcal F_a=-\beta^{-1}\log Z_a$（$a=0,1$）、$\Delta\mathcal F=\mathcal F_1-\mathcal F_0$。下面的等式把一个平衡量 $\Delta\mathcal F$ 和过程不必平衡的功样本联系起来。

## 11.2 正逆向的比值、指数平均与左尾

**定理 11.1（有限维功涨落关系）。** 在两次测量实验中，对于正向可能出现的任何功值 $w$，
$$
\mathbb P_{\mathrm F}(W=w)
 =e^{\beta(w-\Delta\mathcal F)}
     \mathbb P_{\mathrm R}(W_{\mathrm R}=-w), \qquad
\mathbb E_{\mathrm F}e^{-\beta W}=e^{-\beta\Delta\mathcal F}. \tag{11.2}
$$
因此 $\mathbb E_{\mathrm F}W\ge\Delta\mathcal F$，且对 $u>0$ 有
$$
\mathbb P_{\mathrm F}(W\le\Delta\mathcal F-u)\le e^{-\beta u}.
\tag{11.3}
$$

**证明。** 若 $G_{ij}>0$，则两套实验记录的同一对读数反过来出现的概率比为
$$
\frac{p_{\mathrm F}(i,j)}{p_{\mathrm R}(j,i)}
=\frac{Z_1}{Z_0}\,e^{\beta(E'_j-E_i)}
=e^{\beta(E'_j-E_i-\Delta\mathcal F)} .
$$
若 $G_{ij}=0$，两个概率同时为零。因此可把每个固定 $w=E'_j-E_i$ 的若干项加起来，得到（11.2）的第一个等式。两边乘 $e^{-\beta w}$ 再对 $w$ 求和，右侧逆向的概率之和为一，得到第二式。Jensen 不等式推出平均功下界；在事件 $W\le\Delta\mathcal F-u$ 上，随机量 $e^{-\beta(W-\Delta\mathcal F)}$ 至少为 $e^{\beta u}$，而其期望为一，故得到（11.3）。

（11.2）分别是此设置中的 Crooks 比值与 Jarzynski 等式。另一种检查第二式的方法是从（11.1）直接求和：乘 $e^{-\beta(E'_j-E_i)}$ 后初态能量因子消失，按列求和即得到 $Z_1/Z_0$。更一般地，任意实数 $s$ 下有有限的指数矩
$$
M_{\mathrm F}(s)=\mathbb E_{\mathrm F} e^{-sW}
  =\operatorname{Tr}\big(e^{-sH_1}Ue^{sH_0}\rho_0 U^*\big)
  =e^{-\beta\Delta\mathcal F}M_{\mathrm R}(\beta-s), \tag{11.4}
$$
其中 $M_{\mathrm R}(s)=\mathbb E_{\mathrm R}e^{-sW_{\mathrm R}}$。前一个等号由谱分解给出，后一个等号由（11.2）第一个式子乘 $e^{-sw}$ 后求和给出。矩阵一般不对易，不能擅自把迹里的两个指数合并成一个能量差算符的指数。

## 11.3 平均损失与哪一种分布不同有关

由行和、列和及 $\sum_i P_i\rho_0 P_i=\rho_0$，正向功的平均值正是 $\operatorname{Tr}(H_1U\rho_0U^*)-\operatorname{Tr}(H_0\rho_0)$。用 $p_{\rm R}^{\leftarrow}(i,j)=p_{\mathrm R}(j,i)$ 表示逆向读数按正向索引排列；同样记 $p_W,p_{-W_{\mathrm R}}$ 为同一功坐标下的两个分布。

**命题 11.2（同一个平均差额，三种相对熵写法）。** 记 $D$ 为概率分布的相对熵、$D_{\mathrm{rel}}$ 为第三章的矩阵相对熵，则
$$
\beta(\mathbb E_{\mathrm F} W-\Delta\mathcal F)
  =D(p_{\mathrm F}\Vert p_{\rm R}^{\leftarrow})
  =D(p_W\Vert p_{-W_{\mathrm R}})
  =D_{\mathrm{rel}}(U\rho_0U^*\Vert\rho_1). \tag{11.5}
$$
平均功达到下界当且仅当 $U\rho_0U^*=\rho_1$。

**证明。** 由上述比值，每个有正概率的联合读数的对数比正好是 $\beta(E'_j-E_i-\Delta\mathcal F)$。取期望得第一个等式；聚合到功的分布后，对数比仍是同一函数，由（11.2）可得第二个等式。最后令 $\sigma=U\rho_0U^*$。由于 $\sigma$ 与 $\rho_0$ 酉等价，二者熵相同，所以
$$
D_{\mathrm{rel}}(\sigma\Vert\rho_1)
 =\operatorname{Tr}(\rho_0\log\rho_0)+\beta\operatorname{Tr}(H_1\sigma)+\log Z_1
 =\beta(\mathbb E_{\mathrm F} W-\Delta\mathcal F).
$$
第三章引理 3.2 的等号条件即给最后一句。这里合并同功值的结果没有减小相对熵，是因为概率比已经只依赖功值；这不是对任意测量数据丢弃信息的一般结论。

**例题 11.3（循环可在单次抽功，但平均不能）。** 取 $H_0=H_1=\operatorname{diag}(0,\Delta)$，$\Delta>0$，设两个基向量在 $U$ 下互相跃迁的概率为同一个 $q\in[0,1]$。记 $p_0=(1+e^{-\beta\Delta})^{-1}$、$p_1=1-p_0$。则 $W=+\Delta$ 的概率是 $qp_0$，$W=-\Delta$ 的概率是 $qp_1$，其余概率 $1-q$ 落在 $0$。因此 $q>0$ 时，单次测量可以得到负功，平均功却为 $q\Delta(p_0-p_1)>0$。这与上章的被动性完全一致，因为被动性只对平均能量作陈述。

两次能量测量下量子功指数矩的原始推导可读 [Talkner、Lutz 与 Hänggi（2007）](https://doi.org/10.1103/PhysRevE.75.050102)。本章假定封闭酉过程、精确投影测量以及初态确是相应 Hamiltonian 的 Gibbs 态；不能直接套用到带热浴的过程或有初始能量相干的任意状态。

## 习题

[查看本章题解](SOLUTIONS.md#第十一章)

<div data-mb-exercise="ch11-ex01">

**11.1** 若 $H_1=H_0+cI$ 且 $U$ 与 $H_0$ 交换，求正、逆向功的分布与自由能变化，并验证（11.4）。

</div>

<div data-mb-exercise="ch11-ex02">

**11.2** 在例题 11.3 中，取 $\beta\Delta=\log2$、$q=1/4$。列出正向三个功值的概率，精确求均值及方差，并核对指数平均。

</div>

<div data-mb-exercise="ch11-ex03">

**11.3** 取 $H_0=\operatorname{diag}(0,0,2)$、$H_1=\operatorname{diag}(0,1,1)$、$U=I$、$\beta=\log2$。列出所有非零联合概率（正向与逆向），并直接核对正向指数平均。

</div>

<div data-mb-exercise="ch11-ex04">

**11.4** 设 $H_0=H_1=\Delta\operatorname{diag}(0,1)$、$\Delta>0$，令 $U=2^{-1/2}\begin{pmatrix}1&1\\1&-1\end{pmatrix}$。比较两次测量的功的支撑与算符 $U^*H_1U-H_0$ 的谱。为什么二者不可用同一次投影测量代替？

</div>

<div data-mb-exercise="ch11-ex05">

**11.5** 证明在本章的设定中，下列条件等价：平均功达到下界；$H_1=UH_0U^*+\Delta\mathcal F I$；正向测得的功几乎必为常数。请把最后一个常数也确定下来。

</div>
