# 第十章　随机方差何时能除掉，何时不能

有的实验开始前就选定一个噪声档位；它让统计量的波动有时大、有时小。若档位虽然随机，但整场实验的方差确实听这个开局变量，我们可以用它调整最后的尺度。另一种看似相同的办法，是等前半场已经偏高时才决定加入更多噪声；这时“最后噪声较大”的消息也暴露了前半场的结果，除以标准差可能无济于事。本章将这两种随机方差分开，并说明不知道条件方差时，什么时候可以用实际观察到的平方增量代替它。

## 10.1 方差的主尺度若开局已知，可得到混合正态

沿用[第九章](09_martingale_clt_for_small_increments.md)的有限三角阵设定，包括确定的统一小跳幅 $b_n\to0$。$S_n,V_n$ 仍是全行差值和及其可预测二次变差。

**定理 10.1（初始可见的随机尺度）。** 假设 $C_n\ge0$ 对 $\mathcal F_{n,0}$ 可测，$V_n-C_n\to0$ 依概率，且 $C_n\Rightarrow C$，其中 $C$ 有限。则
$$
(C_n,S_n)\Rightarrow (C,\sqrt C\,G),
$$
其中 $G\sim N(0,1)$ 可取为与 $C$ 独立。如果 $\mathbb P(C>0)=1$，还可取 $S_n/\sqrt{V_n}\Rightarrow N(0,1)$，在 $V_n=0$ 的事件上任意指定有限值不影响极限。

**证明。** 固定实数 $s,u$，令 $c=u^2/2$，并取常数 $K>0$。只在开局事件 $A_n=\{C_n\le K\}$ 上比较，且像上章那样以预算 $K+1$ 停止。$A_n$ 上改动整行的事件概率至多 $\mathbb P(|V_n-C_n|>1)\to0$。写 $\widetilde S,\widetilde V$ 为改动后的全行量；在 $A_n$ 上，$\widetilde V-C_n$ 的依概率误差消失，即 $\mathbf 1_{A_n}(\widetilde V-C_n)\to0$ 依概率，且两者都受 $K+1$ 控制。

用引理 9.1 取 $Z_n=\mathbf1_{A_n}e^{is C_n-c C_n}$，它在开局可测且模不超过 $1$。于是
$$
\mathbb E[\mathbf 1_{A_n}e^{is C_n+iu\widetilde S} e^{c(\widetilde V-C_n)}]
-\mathbb E[\mathbf 1_{A_n} e^{isC_n-c C_n}]\longrightarrow0.
$$
有界性让我们在左边删去趋于 $1$ 的实指数因子，并把 $\widetilde S$ 换回 $S_n$。再去掉 $A_n$，两项新增误差合计至多 $2\mathbb P(C_n>K)$；由弱收敛带来的紧性，让 $K\to\infty$ 得
$$
\mathbb E[e^{is C_n+iu S_n}]-\mathbb E[e^{isC_n-cC_n}]\longrightarrow0.
$$
右项趋于 $\mathbb E[e^{isC-cC}]$，正是 $(C,\sqrt C\,G)$ 的联合特征函数，所以得到联合极限。又因 $V_n-C_n\to0$ 依概率，$V_n$ 可以替代联合极限中的 $C_n$；在极限 $C>0$ 的情况下，连续映射给除法结论。 $\square$

## 10.2 从可预测方差换成实际记录

定义实现方差 $\widehat V_n=\sum_k d_{n,k}^2$，它只需要观测各差值，而不需要另算每项的条件方差。

**命题 10.2（平方差值足以估计总尺度）。** 在有界小跳的条件下，若 $V_n$ 紧，则 $\widehat V_n-V_n\to0$ 依概率。尤其在定理 10.1 的正尺度情形，可改为 $S_n/\sqrt{\widehat V_n}\Rightarrow N(0,1)$。

**证明。** 仍取预算 $K$，令 $I_{n,k}=\mathbf1_{\{V_{n,k}\le K\}}$。$\Delta_{n,k}=I_{n,k}(d_{n,k}^2-v_{n,k})$ 是鞅差，且
$$
\mathbb E[\Delta_{n,k}^2\mid\mathcal F_{n,k-1}]
\le I_{n,k}\mathbb E[d_{n,k}^4\mid\mathcal F_{n,k-1}]
\le b_n^2 I_{n,k}v_{n,k}.
$$
鞅差的二阶正交性给停下后的和的平方期望至多 $b_n^2 K$。在 $V_n\le K$ 时此和恰是 $\widehat V_n-V_n$，所以对每个 $\eta>0$，
$$
\mathbb P(|\widehat V_n-V_n|>\eta)
\le \mathbb P(V_n>K)+b_n^2K/\eta^2 .
$$
先让 $n$ 增大，再用紧性让 $K$ 增大，得到一致性；第二个结论由上述联合极限与连续映射得到。 $\square$

## 10.3 内生尺度的反例：方差增加是因为前半段已偏高

**例 10.3（不是每个随机方差都能形成正态混合）。** 取两组各 $n$ 个独立等概率符号，令标准化和分别为 $U_n,W_n$（各除以 $\sqrt n$）。前半段照常计入 $U_n$；只有在 $U_n>0$ 时，才把后半段 $W_n$ 计入。各步仍是小跳鞅差：第二段的开关在该段开始前已经确定。全行和及其方差为
$$
S_n=U_n+\mathbf1_{\{U_n>0\}}W_n,\qquad V_n=1+\mathbf1_{\{U_n>0\}}.
$$
独立中心极限定理给 $(U_n,W_n)\Rightarrow(G_1,G_2)$，这里 $G_1,G_2$ 独立标准正态。虽然指示函数在零处不连续，但 $G_1$ 在零没有质量，故联合极限为
$$
(V,S)=\big(1+\mathbf1_{\{G_1>0\}},\ G_1+\mathbf1_{\{G_1>0\}}G_2\big).
$$
当 $V=1$ 时，$S$ 几乎必然不正，不可能是给定 $V=1$ 的中心正态。这也说明“第二段的开关可预测”不足以替代“整行的尺度开局已知”这个充分条件。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**练习 10.1。** 开局独立选择 $C=1$ 或 $4$，概率分别 $1/3,2/3$。令每个差值是独立等概率符号乘 $\sqrt{C/n}$，共 $n$ 个。求 $S_n$ 的极限律、该极限的二阶矩和四阶矩。它是不是方差相同的单个正态？

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2。** 对 $d_{n,k}=(B_k-p)/\sqrt n$，其中 $B_k$ 独立 Bernoulli$(p)$、$0<p<1$，直接求 $\widehat V_n-V_n$ 的方差，并检查 $p=1/2$ 时的情况。

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3。** 初始 $C$ 以各 $1/2$ 的概率取 $0,1$；给定 $C$，每步是独立等概率符号乘 $\sqrt{C/n}$。约定 $V_n=0$ 时标准化值为 $0$，求标准化统计量的极限律。这个例子说明哪个假设不能省略？

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4。** 计算例 10.3 中极限 $\mathbb P(S>0)$，并判断除以 $\sqrt V$ 之后的极限是否为标准正态。可用 $\int_0^\infty \phi(x)\Phi(x)\,dx$，其中 $\phi,\Phi$ 是标准正态密度、分布函数。

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5。** 若 $|d_{n,k}|\le2/\sqrt n$，且 $V_n\le3$ 几乎必然，给出 $\mathbb P(|\widehat V_n-V_n|>1/10)$ 的界。在这一界中是否需要假设各差值独立？该界本身能否证明标准化统计量正态？

</div>
