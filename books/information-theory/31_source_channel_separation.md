# 第三十一章　信源压缩和带噪传输何时可以分开

一台仪器要把量化后的读数送过一条会擦掉部分信号的线路。压缩可以减少需要传送的编号，纠错则要在物理信号中留出辨认的余地。如果每两项读数能用三次线路，信源侧的每项比特数和信道侧的每次比特数就有了可比较的单位。还要区分两种要求。整块必须正确恢复时，错一个读数就算失败。若只要求平均每项的失真够小，少量错误的代价可以被长块分摊。

## 31.1 先把线路次数折算到每项读数

设非空有限字母表 $\mathcal S$ 上的信源 $S_1,S_2,\ldots$ 独立同分布于 $p$。用 $\mathcal A$ 和 $\mathcal B$ 分别记非空有限信道输入、输出字母表，$W(b\mid a)$ 为单次信道。块长 $n\ge1$ 的源记录记作 $S^n$，可用信道 $m=m_n$ 次。编码器把 $S^n$ 映为 $A^m$，然后信道按
$$
W^m(b^m\mid a^m)=\prod_{j=1}^m W(b_j\mid a_j)
$$
产生输出 $B^m$。解码器只看 $B^m$，用确定函数给出 $\widehat S^n$。无损问题取编码器 $f_n:\mathcal S^n\to\mathcal A^m$、解码器 $g_n:\mathcal B^m\to\mathcal S^n$。若 $m=0$，信道输入和输出都只有一个空串，空乘积为一。编码器在发送前确定整条输入，不使用输出反馈。

设 $m_n/n\to\kappa$，其中 $0\le\kappa<\infty$。对数以 $2$ 为底，$H(p)$ 的单位是每源符号的比特数，[第十三章](13_noisy_channel_coding_and_random_codebooks.md)的容量
$$
C=\max_{P_A} I(A;B)
$$
以每次信道使用的比特数计，故 $\kappa C$ 是与 $H(p)$ 同单位的渐近传输预算。无损传输要求整块错误概率 $\Pr\{\widehat S^n\ne S^n\}$ 趋于零。

**定理 31.1（严格有余量时可分开编码）。** 若 $H(p)<\kappa C$，则存在一列无损问题的编码器与解码器，使整块错误概率趋于零。

**证明。** 由于不等式严格，可先选每次信道使用的速率 $0<r_{\rm c}<C$，再选每源符号的速率 $r_{\rm s}$，使 $H(p)<r_{\rm s}<\kappa r_{\rm c}$。[第七章命题 7.1](07_typical_sequences_and_entropy_rate.md)和[第八章定理 8.5](08_lossless_source_coding_and_kraft.md)给出一张压缩表，使用至多 $2^{\lfloor nr_{\rm s}\rfloor}$ 个编号，输入记录经编号直接复原时，错误概率 $\epsilon_{{\rm s},n}$ 趋于零。

第十三章的构造在 $m$ 次使用的信道上给出 $\lfloor 2^{mr_{\rm c}}\rfloor$ 条消息，平均错误概率趋于零。删去每条条件误差超过平均值两倍的消息，剩下至少一半，最大条件错误概率 $\epsilon_{{\rm c},m}$ 趋于零。因为 $(mr_{\rm c}-nr_{\rm s})/n\to\kappa r_{\rm c}-r_{\rm s}>0$，对充分大的 $n$ 有 $mr_{\rm c}-nr_{\rm s}>2$。保留的消息数至少为 $2^{mr_{\rm c}-2}$，足以给每个压缩编号安排一条。信道解码若输出未分给压缩表的标号，就改成任一有效编号。这一步不会使原先正确收到的编号变错。

记录经压缩得到的编号可能很不均匀。最大条件错误界仍对每个可能编号成立，按实际编号分布加权后，信道层的错误概率至多为 $\epsilon_{{\rm c},m}$。若信道层正确且这条源记录能由压缩表还原，最终解码就正确。总错误概率至多为 $\epsilon_{{\rm s},n}+\epsilon_{{\rm c},m}$，随 $n\to\infty$ 趋于零。$\square$

如果编码器直接将读数映为信道输入，手里并无显式的压缩编号。要给这种方案作逆向判断，得直接核算每个源块的概率与对应输出的概率。

## 31.2 联合设计越不过无损传输的门槛

令 $q_*$ 为[第十四章](14_capacity_radius_and_strong_converse.md)选出的最优输出参照。每个可达输出在 $q_*$ 下有正概率，且每一输入行都满足 $D(W(\cdot\mid a)\|q_*)\le C$。对实际生成的 $(S^n,B^m)$，定义
$$
J_n=-\log_2 p^{\otimes n}(S^n),\qquad
L_m=\log_2\frac{W^m(B^m\mid f_n(S^n))}{q_*^{\otimes m}(B^m)} .
$$
取到的源块和信道输出几乎必然有正概率，所以两个量有限。若 $m=0$，取 $L_0=0$。

**引理 31.2（源块与输出的联合计数界）。** 对任意给定的编码器、解码器和 $\gamma>0$，整块正确概率满足
$$
\Pr\{\widehat S^n=S^n\}
\le \Pr\{J_n-L_m\le\gamma\}+2^{-\gamma}.
\tag{31.1}
$$

**证明。** 在事件 $J_n-L_m>\gamma$ 上，一个实际源输出对 $(s,b)$ 的联合概率满足
$$
p^{\otimes n}(s)W^m(b\mid f_n(s))<2^{-\gamma}q_*^{\otimes m}(b).
$$
对此事件中的正确解码对求和。每个 $b$ 只可能在 $s=g_n(b)$ 时贡献一项，所得总和至多 $2^{-\gamma}$。在 $J_n-L_m\le\gamma$ 一侧，以整个事件的概率上界成功部分，得 (31.1)。$\square$

**定理 31.3（严格低于需求时的无损强逆）。** 若 $\kappa C<H(p)$，则任意一列编码器与解码器的整块正确概率趋于零。

**证明。** 取 $\delta=(H(p)-\kappa C)/4>0$。对充分大的 $n$，有 $mC\le n(H(p)-3\delta)$。$J_n$ 是 $n$ 个独立同分布的有限值之和，均值为 $nH(p)$，方差为 $nV_{\rm s}$，其中 $V_{\rm s}=\operatorname{Var}[-\log_2 p(S_1)]$。固定源块后，信道输入随之确定。此时 $L_m$ 是 $m$ 个独立项之和，均值至多 $mC$，方差至多 $mV_{\rm c}$，其中 $V_{\rm c}$ 是第十四章 §14.3 中的单行方差上界。Chebyshev 不等式分别给出
$$
\begin{aligned}
\Pr\{J_n<n(H(p)-\delta)\}&\le\frac{V_{\rm s}}{n\delta^2},\\
\Pr\{L_m>n(H(p)-2\delta)\mid S^n=s\}&\le\frac{mV_{\rm c}}{n^2\delta^2}
\end{aligned}
$$
对每个正概率的 $s$ 成立。第二个估计对 $s$ 求平均后右侧不变。若两件坏事都未发生，则 $J_n-L_m\ge n\delta$。将 $\gamma=n\delta/2$ 代入 (31.1)，由并集界得
$$
\Pr\{\widehat S^n=S^n\}
\le \frac{V_{\rm s}}{n\delta^2}+\frac{mV_{\rm c}}{n^2\delta^2}+2^{-n\delta/2}.
$$
比率 $m/n$ 有限且收敛，所以三项都趋于零。$\square$

等号要看块长序列。例如公平二元源经过无噪二元信道，有 $H(p)=C=1$。若 $m_n=n$，逐位发送就总能恢复。若 $m_n=n-1$，同样有 $\kappa=1$，但信道只有 $2^{n-1}$ 种输出，每种至多正确复原一个等概率源块，正确概率至多 $1/2$。若源是确定的，则只输出已知记录即可无损恢复，包括 $\kappa C=H(p)=0$ 的情形。

## 31.3 平均失真只为每项复原结果计价

现在让解码器取值于 $\widehat{\mathcal S}^n$，其中 $\widehat{\mathcal S}$ 为非空有限复原字母表。给定失真表 $d:\mathcal S\times\widehat{\mathcal S}\to[0,d_{\max}]$，令
$$
\bar D_n=\frac1n\sum_{i=1}^n\mathbb E d(S_i,\widehat S_i).
$$
称 $D\ge0$ 可达到，若存在一列这样的块码使 $\limsup_{n\to\infty}\bar D_n\le D$。记 $R(D)$ 为[第十一章](11_finite_source_rate_distortion.md)中边缘为 $p$、失真表为 $d$ 的率失真函数。逐行选最好复原得到最小可能失真 $D_{\min}$，总输出同一符号能达到的最小失真记作 $D_0$。

**定理 31.4（平均期望失真下的分离定理）。** 在上述模型和极限定义下，$D$ 可达到当且仅当 $R(D)\le\kappa C$。

**证明（必要性）。** 首先用[第十二章定理 12.1](12_lossy_block_coding_theorem.md)的逐坐标论证。源符号独立，条件化减少熵，所以
$$
I(S^n;\widehat S^n)\ge\sum_{i=1}^n I(S_i;\widehat S_i)
\ge nR(\bar D_n).
$$
最后一步对各位置的失真用 $R$ 的凸性。另一方面，$S^n\to A^m\to B^m\to\widehat S^n$ 给出数据处理不等式，而信道无记忆给 $H(B^m\mid A^m)=\sum_jH(B_j\mid A_j)$。加上 $H(B^m)\le\sum_j H(B_j)$，得到
$$
I(S^n;\widehat S^n)\le I(A^m;B^m)
\le\sum_{j=1}^m I(A_j;B_j)\le mC.
\tag{31.2}
$$
若 $m=0$，复原是常量，上界为零。两侧合起来给有限块不等式 $nR(\bar D_n)\le mC$。可达到的 $D$ 必不小于 $D_{\min}$。对任意 $\eta>0$，最终 $\bar D_n\le D+\eta$，所以 $R(D+\eta)\le (m_n/n)C$，令 $n\to\infty$ 得 $R(D+\eta)\le\kappa C$。由第十二章 §12.2 的右连续性，令 $\eta\downarrow0$ 得必要性。

**证明（充分性）。** 先设 $R(D)<\kappa C$。固定 $0<r_{\rm c}<C$ 及 $R(D)<r_{\rm s}<\kappa r_{\rm c}$。对任给的 $\eta>0$，从第十一章选达到 $R(D)$ 的测试信道，再对它用第十二章定理 12.2。选小于 $r_{\rm s}-R(D)$ 与 $\eta/2$ 的松弛量，便能从某个块长起用至多 $2^{nr_{\rm s}}$ 个编号将期望失真控制在 $D+\eta/2$。用定理 31.1 相同的删码与配号方式传送这些编号。编号接收正确时，复原与源压缩表给出的一样。编号出错时，平均每项失真至多 $d_{\max}$，故使用信道后的失真至多为
$$
D+\eta/2+d_{\max}\epsilon_{{\rm c},m}.
$$
对充分大的 $n$，这个值不超过 $D+\eta$。

若 $R(D)=\kappa C=0$，则 $D\ge D_0$，用最优常量复原即可。若 $R(D)=\kappa C>0$，则 $D<D_0$。对 $0<\lambda<1$，取 $D_\lambda=(1-\lambda)D+\lambda D_0$。凸性给
$$
R(D_\lambda)\le(1-\lambda)R(D)+\lambda R(D_0)<\kappa C.
$$
对任给 $\eta>0$，先选足够小的 $\lambda$ 使 $D_\lambda<D+\eta/2$，再在刚证的严格情形里给 $D_\lambda$ 预留 $\eta/2$ 的失真松弛，最终失真至多 $D+\eta$。在所有情形中，对每个整数 $j\ge1$，从某个块长 $N_j$ 起都有失真至多 $D+1/j$ 的码。将 $N_j$ 取成严格递增，令 $N_j\le n<N_{j+1}$ 时使用第 $j$ 个保证对应的码，得到 $\limsup_n\bar D_n\le D$。$\square$

等号可达用的是失真容差随块长消失。若换成公平二元源的 Hamming 失真，沿用 $m_n=n-1$ 的无噪信道，发送前 $n-1$ 位并补一个零，平均失真为 $1/(2n)$，整块正确概率却仍只有 $1/2$。

## 31.4 两项读数换三次擦除信道

取 $S_i\sim\operatorname{Bernoulli}(1/4)$，用擦除率为 $1/2$ 的二元擦除信道传送，每两项读数分配三次信道使用，例如 $m_n=\lfloor 3n/2\rfloor$。由[第五章](05_finite_channel_capacity_binary_erasure.md)，单次使用容量为 $1/2$ 比特，每项读数的预算是 $3/4$ 比特。整块无损恢复需要跨过 $H(p)=h_2(1/4)\approx0.8113$ 的门槛，因此任何方案的无损正确概率都趋于零。

若一项读数传错便计一单位失真，由定理 11.2，目标 $D=1/16$ 只需
$$
R(1/16)=h_2(1/4)-h_2(1/16)\approx0.4740
$$
比特每源符号。于是可以先量化到少量复原模板，再用擦除信道的长块码传模板编号。若要找这条线路下的最小极限平均失真，只需在 $[0,1/4]$ 上求唯一的 $D_*$，使 $h_2(D_*)=h_2(1/4)-3/4$。二元熵在该区间连续严格递增，所以所有更小的目标都超出预算，$D_*$ 本身按定理 31.4 的极限口径可达到。

## 习题

[查看本章题解](SOLUTIONS.md#第三十一章)

<div data-mb-exercise="ch31-ex01">

**练习 31.1（核算单位）。** 一个 $\operatorname{Bernoulli}(1/4)$ 独立源通过擦除率为 $1/4$ 的二元擦除信道。分别取 $m_n=n$ 和 $m_n=\lceil6n/5\rceil$，判断长块无损传输能否可靠，并说明每项读数能用的比特预算。

</div>

<div data-mb-exercise="ch31-ex02">

**练习 31.2（同一个比率的两列块长）。** 对公平二元独立源和无噪二元信道，设 $0\le m\le n$，求最优整块正确概率并构造达到它的码。把结果分别用于 $m_n=n$ 和 $m_n=n-\lceil\sqrt n\rceil$，比较 $\kappa$ 与正确概率的极限。

</div>

<div data-mb-exercise="ch31-ex03">

**练习 31.3（整块错误与每项失真）。** 沿用练习 31.2 中 $m_n=n-\lceil\sqrt n\rceil$ 的码，发送前 $m_n$ 位，剩余位置复原为零。求平均每项 Hamming 失真，说明它与整块正确概率为何能同时趋于零，并核对定理 31.4 在 $D=0$ 时的判据。

</div>

<div data-mb-exercise="ch31-ex04">

**练习 31.4（不均匀编号的错误率）。** 在能发送 $M\ge2$ 个不同码字的无噪信道上，为每个编号选一个码字，构造一个译码器，使均匀发送编号时平均错误概率为 $1/M$，但实际只有第一个编号出现时错误概率为一。指出定理 31.1 中哪一步排除了这一问题。

</div>

<div data-mb-exercise="ch31-ex05">

**练习 31.5（反求最小可达失真）。** 公平二元独立源经擦除率为 $1/2$ 的二元擦除信道发送，令 $m_n=n$、失真为 Hamming 失真。写出最小极限平均失真满足的方程，判断 $D=0.10$ 与 $D=0.12$ 是否可达到，说明如何处理等号。

</div>
