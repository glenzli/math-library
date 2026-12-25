# 第二十九章　为什么衰减刚过一半，重复很多次也无法传送任意量子态

单个比特经过振幅阻尼以后，哪怕损失超过一半，也不意味着每种输入都变成同一个输出。例如两个不同的初始占据仍然有不同的读数。那么为什么又说它的量子容量变成零？容量要求的不是识别几个已知的输入，而是在大量独立通道使用上编码，使任意量子信息及其与外部参考的关联都能以趋零误差恢复。本章利用前一章对系统和环境的精确分工，说明何时逐次输入已经最优，何时连把很多次输入一起纠缠起来也无法获得正速率。

## 29.1　先分清相干信息和容量

本章的 von Neumann 熵 $S$ 与二元熵 $h_2$ 都用以二为底的对数。对 $\rho_A$ 的纯化 $|\psi\rangle_{RA}$，令 $\omega_{RBE}$ 为通过 Stinespring 等距变换得到的纯态。单次输入的相干信息定义为
$$
 I_c(\rho,\mathcal N)=S(B)_\omega-S(E)_\omega
                    =-S(R|B)_\omega .
 \tag{29.1}
$$
最后一个式子用到 $S(E)=S(RB)$。无辅助量子容量 $Q(\mathcal N)$ 以每次通道使用所能可靠传送的量子比特计；假定各次使用独立地实施同一 $\mathcal N$，不另给侧通道或预先共享的纠缠。标准量子编码定理给出
$$
 Q(\mathcal N)=\lim_{n\to\infty}\frac1n\,\max_{\rho_{A^n}}
             I_c(\rho_{A^n},\mathcal N^{\otimes n}).
 \tag{29.2}
$$
这是调用的编码定理，而非从单次熵差自动得来的操作等式；可参看 [Devetak 的量子容量证明](https://arxiv.org/abs/quant-ph/0304127)。最大值允许纠缠输入，不能单凭产品态可用就把多次优化去掉。

## 29.2　可降级使合并输入无额外收益，反可降级使容量为零

**定理 29.1（用输出侧的局部模拟化简容量）。** 若 $\mathcal N$ 可降级，则
$$
 Q(\mathcal N)=\max_{\rho_A}I_c(\rho_A,\mathcal N).
 \tag{29.3}
$$
此时 $I_c(\rho_A,\mathcal N)$ 是输入态 $\rho_A$ 的凹函数。若 $\mathcal N$ 反可降级，则 $Q(\mathcal N)=0$。

**证明。** 对可降级情形，设 $\mathcal N^c=\mathcal D\circ\mathcal N$。任意联合输入经过多次独立等距映射后，环境边缘态由 $\mathcal D^{\otimes n}$ 作用于 $B^n$ 边缘态取得。定义总相关量
$$
 {\cal T}(B^n)=\sum_i S(B_i)-S(B^n)
       =D\!\left(\omega_{B^n}\ \big\|\ \bigotimes_i\omega_{B_i}\right).
$$
右侧是量子相对熵，对 $\mathcal D^{\otimes n}$ 作数据处理得 $\mathcal T(B^n)\ge\mathcal T(E^n)$。所以
$$
 I_c(\rho_{A^n},\mathcal N^{\otimes n})
  =\sum_i I_c(\rho_{A_i},\mathcal N)-\mathcal T(B^n)+\mathcal T(E^n)
  \le n\max_\rho I_c(\rho,\mathcal N).
$$
相同的最优单次输入做成产品态可以取等，证明 (29.3)。凹性则对 $\mathcal D$ 取等距实现 $B\to E'F$：输出满足 $S(E'F)=S(B)$ 和 $S(E')=S(E)$，故 $I_c=S(F|E')$。条件熵由强次可加性知是凹的，而这个输出态线性依赖输入，故 $I_c$ 也凹。

反可降级时，由 $E$ 到 $B$ 的局部模拟及互信息的数据处理不等式，$I(R;B)\le I(R;E)$。纯态 $RBE$ 使这两量之差为 $2[S(B)-S(E)]$，故所有输入 $I_c\le0$。纯输入可得 $I_c=0$，故优化值为零；同一反可降级模拟对张量幂仍成立，于是 (29.2) 给零容量。$\square$

## 29.3　振幅阻尼最终只剩一个占据变量

设 $\mathcal N=\mathcal A_\gamma$。在 $\gamma\le1/2$，上一章给可降级，且系统与环境通道都对相位旋转 $|1\rangle\mapsto e^{i\vartheta}|1\rangle$ 协变。用输入 $\rho$ 和相位反号后的输入各取一半，两个输入的熵差原本相同，而平均输入只是将非对角项去掉。由凹性，平均不降低 $I_c$，因此可优化激发占据 $x\in[0,1]$ 的对角态 $\operatorname{diag}(1-x,x)$。代 (28.2)–(28.3) 得
$$
 Q(\mathcal A_\gamma)=
 \begin{cases}
 \displaystyle\max_{0\le x\le1}
     \bigl[h_2((1-\gamma)x)-h_2(\gamma x)\bigr],&0\le\gamma\le1/2,\\[4pt]
 0,&1/2\le\gamma\le1 .
 \end{cases}
 \tag{29.4}
$$
其中 $h_2(u)=-u\log_2u-(1-u)\log_2(1-u)$，端点用连续延拓。在首种情形且 $\gamma<1/2$，取足够小的正 $x$，两个熵自变量都在 $[0,1/2)$，前者较大，故容量严格正。$\gamma=0$ 给一个无噪声量子比特，容量恰为一；$\gamma=1/2$ 时两个边缘态完全相同，所有输入的相干信息都是零。越过该阈值，即使系统输出依然能区分一些经典输入，量子容量依旧是零。这类振幅阻尼容量的早期具体计算见 [Giovannetti 与 Fazio](https://doi.org/10.1103/PhysRevA.71.032314)。

还能看出容量从正侧接近零的斜率。若 $\gamma=1/2-\delta$、固定 $0\le x\le1$，对 $h_2$ 的两个对称自变量展开，得到
$$
 h_2((1/2+\delta)x)-h_2((1/2-\delta)x)
 =2\delta\,x\log_2\frac{2-x}{x}+O(\delta^3).
 \tag{29.5}
$$
这里余项可对整个 $x$ 区间一致取界：当 $x>0$ 且 $\delta\le1/4$，Taylor 区间内的自变量在 $[x/4,3x/4]$，$|h_2'''|$ 至多为常数乘 $x^{-2}$；乘上 $(\delta x)^3$ 即得界，$x=0$ 时直接取零。于是求最大值与这一首项展开相容：
$$
 Q(\mathcal A_{1/2-\delta})
   =\frac{4W(e^{-1})}{\ln 2}\,\delta+O(\delta^3),
 \tag{29.6}
$$
其中 $W(e^{-1})>0$ 表示 $u e^u=e^{-1}$ 的唯一正解，常数的计算见习题。这个阈值与最大值描述的是无辅助的、同一个阻尼模型无记忆地重复使用的极限，不给出有限块长或带额外辅助资源时的速率。

## 习题

<div data-mb-exercise="ch29-ex01">

**29.1　用参考系统核对反可降级的符号。** 从纯态 $RBE$ 证明 $2I_c=I(R;B)-I(R;E)$，并说明有 $E\to B$ 的局部模拟时，为什么对任意块长输入也不会出现正相干信息。

</div>

<div data-mb-exercise="ch29-ex02">

**29.2　能否将两种不同的可降级通道一起计算。** 设 $\mathcal N_1,\mathcal N_2$ 分别可降级，不要求它们相同。用总相关量证明 $Q(\mathcal N_1\otimes\mathcal N_2)=Q(\mathcal N_1)+Q(\mathcal N_2)$。在哪一步使用了两条分别的降级映射？

</div>

<div data-mb-exercise="ch29-ex03">

**29.3　同一个输入在阈值两边。** 取最大混合输入 $x=1/2$，分别写出 $\gamma=1/4$ 与 $3/4$ 的相干信息并判断符号。后者的一个负例本身能证明容量为零吗？

</div>

<div data-mb-exercise="ch29-ex04">

**29.4　用于最大化的一元函数只有一个内点最优。** 对 $0\le\gamma<1/2$，令 $f_\gamma(x)=h_2((1-\gamma)x)-h_2(\gamma x)$。求其二阶导数，把它化成一个显示符号的分式，并证明最优 $x$ 唯一且在 $(0,1)$。

</div>

<div data-mb-exercise="ch29-ex05">

**29.5　从阈值左侧计算容量斜率。** 用 $v=(2-x)/x$ 最大化 $x\ln((2-x)/x)$，求最优值，进而核对 (29.6)。为什么 (29.5) 的余项必须对 $x$ 一致控制才方便取最大值？

</div>

[查看习题解答](SOLUTIONS.md#第二十九章)
