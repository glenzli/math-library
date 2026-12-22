# 第七章　弦有弯曲刚度，八度为何会拉宽

第二、三章用整数倍分音来解释拍和音色。在这种理想模型里，低音的第二分音与比它正好高八度的音同频。若弦不仅能被拉紧，也抵抗弯曲，高分音通常会偏到整数倍的上方。这时听哪一对分音来对八度，不再是无关紧要的选择。本章先从一个边界条件明确的弦模型算出这点，再区分音程的听辨目标和调整张力的物理模型。

## 7.1 两种回复力，对短波的影响不同

设长度 $L>0$ 的均匀弦每单位长度质量 $\mu>0$，恒定张力为 $\mathcal T>0$，每个横截面附近有等效弯曲刚度 $K>0$。小幅横向位移 $y(x,t)$ 采用线性方程
$$
\mu y_{tt}=\mathcal T y_{xx}-K y_{xxxx},\qquad 0<x<L.
\tag{7.1}
$$
取**简支**端点条件 $y=y_{xx}=0$ 于 $x=0,L$：端点位置不动，但不把端点斜率锁成零；弯矩项与 $y_{xx}$ 成正比。下面的谱不适用于把两端同时夹死、要求 $y=y_x=0$ 的弦。理想柔弦可用 $K=0$ 的 Dirichlet 模型比较，这时方程降为二阶空间方程。

式（7.1）的符号可以由能量核查。对充分光滑的解，时间导数作用于
$$
\mathcal E(t)=\frac12\int_0^L
\bigl(\mu y_t^2+\mathcal T y_x^2+K y_{xx}^2\bigr)\,dx .
$$
将后两项对 $x$ 分部积分，内部项变为
$\int_0^L(\mu y_{tt}-\mathcal T y_{xx}+K y_{xxxx})y_t\,dx$，边界项为
$[\mathcal T y_x y_t+K y_{xx}y_{xt}-K y_{xxx}y_t]_0^L$。内部由方程为零，边界由 $y_t=y_{xx}=0$ 为零。因此该模型没有能量损失；它只解释谱线位置，不解释实际钢琴音的衰减或各分音的强度。

## 7.2 为什么第几条谱线要用不同的修正

**命题 7.1（简支刚弦的模态频率）。** 对式（7.1）与简支端点条件，令
$$
f_{\rm flex}=\frac1{2L}\sqrt{\mathcal T/\mu},\qquad
\beta=\frac{\pi^2K}{\mathcal T L^2}.
$$
各模态的空间形状为 $\sin(n\pi x/L)$，频率为
$$
f_n=n f_{\rm flex}\sqrt{1+\beta n^2},\qquad n=1,2,\ldots .
\tag{7.2}
$$
这里 $f_{\rm flex}$ 是同样长度、质量与张力的柔弦首频，刚弦实际的首频是 $f_1=f_{\rm flex}\sqrt{1+\beta}$。

**证明。** 对 $s(x)=\sin(n\pi x/L)$，有 $s''=-(n\pi/L)^2s,\ s''''=(n\pi/L)^4s$，端点也满足条件。所以 $y=s(x)\cos(2\pi f_nt)$ 代入式（7.1）给
$\mu(2\pi f_n)^2=\mathcal T(n\pi/L)^2+K(n\pi/L)^4$，整理即得式（7.2）。

为确认没有漏掉其它正频率，设有非零的光滑模态 $v$，其角频率为 $\omega$。以任意正弦模态 $s$ 乘空间方程 $\mu\omega^2v=-\mathcal T v''+K v''''$ 并积分。由 $v,v'',s,s''$ 的端点值都为零，分部积分可把二阶及四阶导数移到 $s$ 上。于是 $\int_0^L vs\,dx$ 乘以 $\mu\omega^2-\mathcal T(n\pi/L)^2-K(n\pi/L)^4$ 必为零。正弦系在 $L^2(0,L)$ 完备，故至少有一个系数不为零；又右侧固有值随 $n$ 严格递增，至多只有一个。这同时确定频率和空间形状。证毕。

相对刚弦**实际**首频，匹配误差在音分坐标中是
$$
\Delta_n=1200\log_2\!\left(\frac{f_n}{n f_1}\right)
=600\log_2\!\left(\frac{1+\beta n^2}{1+\beta}\right).
\tag{7.3}
$$
对 $n>1,\beta>0$，该数为正。固定 $n$，在 $\beta$ 很小时有
$\Delta_n=\frac{600}{\log 2}(n^2-1)\beta+O(\beta^2)$，其中 $\log$ 为自然对数。这是在固定分音编号下的近似，不能在 $n^2\beta$ 已大时照抄线性项。直钢丝钢琴弦的实测非谐性可见 Young 的 [Inharmonicity of Plain Wire Piano Strings](https://doi.org/10.1121/1.1906888)。

## 7.3 像八度一样听，究竟要对齐哪两条谱线

记低音和高音的首频为 $F_{\mathrm L},F_{\mathrm H}$，形状参数分别为 $\beta_{\mathrm L},\beta_{\mathrm H}$。为了只比较两种听辨目标，先把两音的分音相对首频的比例当成给定。在**两音都确实发出指定分音**时，按第二章的拍频模型，要求低音第 $2k$ 条和高音第 $k$ 条重合，就得到
$$
\frac{F_{\mathrm H}}{F_{\mathrm L}}
=2\sqrt{\frac{1+4k^2\beta_{\mathrm L}}{1+\beta_{\mathrm L}}}
   \sqrt{\frac{1+\beta_{\mathrm H}}{1+k^2\beta_{\mathrm H}}}.
\tag{7.4}
$$
这只是两条谱线的频率等式，不是假定其它分音也同时没有拍。特别地，$2:1$ 的条件（$k=1$）不含高音的 $\beta$；只要低音 $\beta_{\mathrm L}>0$，它要求的首频比就大于 $2$。

**例 7.2（同两音，两种要求不同）。** 若 $\beta_{\mathrm L}=\beta_{\mathrm H}=\beta>0$，式（7.4）化为 $2\sqrt{(1+4k^2\beta)/(1+k^2\beta)}$。函数 $(1+4z)/(1+z)$ 随 $z\ge0$ 严格增，所以 $4:2$（$k=2$）比 $2:1$ 要求更宽的首频间距；$6:3$ 又更宽。这一单调性用了相同 $\beta$ 的假设，不能推广到随意两根弦。不同参照分音与人主观调到的八度之间的研究，可参见[这个受试调律实验的原论文](https://acris.aalto.fi/ws/portalfiles/portal/98111997/Effect_of_inharmonicity_on_pitch_perception_and_subjective_tuning_of_piano_tones.pdf)。

若真的在式（7.1）的模型中改动高音弦的张力，$\beta_{\mathrm H}$ 会连带变化；不能用固定 $\beta_{\mathrm H}$ 假装张力已经求出。固定那根弦的 $L_{\mathrm H},\mu_{\mathrm H},K_{\mathrm H}$，给定要对到的低音分音频率 $f_*$，由式（7.2）的平方反解高音第 $k$ 模态满足 $f_{\mathrm H,k}=f_*$ 所需的张力：
$$
\mathcal T_{\mathrm H}
=\frac{4L_{\mathrm H}^2\mu_{\mathrm H}}{k^2}f_*^2
-\frac{\pi^2K_{\mathrm H}k^2}{L_{\mathrm H}^2}.
\tag{7.5}
$$
只有右侧为正时，这个目标才在本章所设的正张力模型中有解。判断两条分音的目标间距和实现该间距所需的物理参数，是两个问题。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1。** 保持 $\mathcal T,\mu,K$ 不变而把 $L$ 加倍，求刚弦首频的新旧比值；再从原参数出发，只把 $\mathcal T$ 变成四倍，求相应比值。各自与柔弦的预期作比较。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2。** 测得 $(f_2/(2f_1))^2=104/101$，假定模型精确。反解 $\beta$，并算 $(f_3/(3f_1))^2$。更一般地，对任意固定 $n>1$，什么范围的平方比能由有限 $\beta\ge0$ 产生？

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3。** 某刚弦首频为 $220$ Hz、$\beta=1/1000$。若高音的首频恰为 $440$ Hz，两音的 $2:1$ 分音对每秒产生几次拍？要消去这一对分音的拍，高音首频要移到哪里、相对 $440$ Hz 增加多少音分？

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4。** 在式（7.4）的固定谱形比较中，取 $\beta_{\mathrm L}=1/100,\ \beta_{\mathrm H}=1/10$。分别比较 $2:1$ 和 $4:2$ 要求的首频比与理想值 $2$ 的大小。为何此例与例 7.2 不矛盾？

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5。** 固定高音弦的 $L,\mu,K$，要让它的第二模态频率恰为给定的 $g>0$。求存在正张力的条件与所需张力，进一步求高音弦实际首频的平方。推导不应把调整后的 $\beta$ 当成原来的常数。

</div>
