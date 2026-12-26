# 第一百五十五章　非平稳截断 Haar 乘积：时变漂移、高斯波动与固定参数大偏差

上一章为固定截断大小的 Haar 酉块求出独立 Beta 对角增量。若每一步从不同大小的酉系统中截取同样的 $n$ 维子空间，截断损失将随时间改变。这里仍然可以完整跟踪独立 QR 增量，但是必须使用累积的确定性漂移和方差，而不是擅自把某个固定参数的 Lyapunov 指数乘上步数。之后，我们还将对固定参数的乘积用 Beta 指数矩及 Haar 重合界得到它的上尾和一部分下尾大偏差。

## 155.1　时变截断参数的独立增量

固定 $n\ge1$，令 $M_a\ge1$ 为任意确定正整数序列。每一步独立地取 $n+M_a$ 阶 Haar 酉阵的左上 $n\times n$ 块 $A_a$，并允许乘确定标量 $c_a>0$。定义 $P_d=(c_d A_d)\cdots(c_1 A_1)$。固定旗标的相邻对数体积增量在步 $a$、方向 $j$ 上为
$$
Y_{a,j}=\log c_a+\tfrac12\log B_{a,j},\qquad B_{a,j}\sim\operatorname{Beta}(k_j,M_a),\quad k_j=n-j+1,
\tag{155.1}
$$
且全部 $B_{a,j}$ 联合独立。这与第 154 章的全 QR 过程证明相同：给定历史，新增因子的右酉不变性仍成立，条件 Beta 律只依赖确定的 $M_a,j$，不依赖过去。设相应均值与方差
$$
\mu_{a,j}=\log c_a+\tfrac12[\psi(k_j)-\psi(k_j+M_a)],\quad
v_{a,j}=\tfrac14[\psi_1(k_j)-\psi_1(k_j+M_a)].
$$
记累积量 $m_{d,j}=\sum_{a\le d}\mu_{a,j}$、$v_{d,j}=\sum_{a\le d}v_{a,j}$。对固定方向 $j$，即使 $M_a$ 任意增长或跳动，仍有
$$
\frac1{4k_j^2}\le v_{a,j}\le\frac14\psi_1(k_j).
\tag{155.2}
$$
因为 $\psi_1$ 的整数递推给 $\psi_1(k_j)-\psi_1(k_j+M_a)=\sum_{h=0}^{M_a-1}(k_j+h)^{-2}$，它至少含首项且至多为无穷尾和 $\psi_1(k_j)$。

## 155.2　任意参数序列下的中心化强大数律和联合 CLT

**定理 155.1（非平稳截断乘积的真实奇异波动）。** 对任意上述确定 $M_a,c_a$ 序列，并按降序排列 $P_d$ 的奇异值 $s_j(P_d)$，有
$$
\frac{\log s_j(P_d)-m_{d,j}}d\to0\quad\text{对所有 }j\text{ 同时几乎必然},
\tag{155.3}
$$
及
$$
\left(\frac{\log s_j(P_d)-m_{d,j}}{\sqrt{v_{d,j}}}\right)_{j=1}^n
\Rightarrow (Z_j)_{j=1}^n,\qquad Z_j\sim N(0,1)\text{ 独立}.
\tag{155.4}
$$
该结论不要求时变漂移的平均值 $m_{d,j}/d$ 存在极限。

**证明。** 先分析固定旗标相邻差 $F_{j,d}-F_{j-1,d}=\sum_{a\le d} Y_{a,j}$。均值可能随 $a$ 改变，但中心化变量的方差由 (155.2) 统一有界。因而 $\sum_a v_{a,j}/a^2<\infty$。由独立中心化变量的 Kolmogorov 收敛判据，级数 $\sum_a(Y_{a,j}-\mu_{a,j})/a$ 几乎必然收敛；再由 Kronecker 引理，得累积中心化和除以 $d$ 趋于零。这给固定旗标的强大数律。

对于联合 CLT，需要控制更高中心矩。对 $Y=\frac12\log B$，其对数指数矩在原点附近为 $\log\Gamma(k+p/2)-\log\Gamma(k)+\log\Gamma(k+M)-\log\Gamma(k+M+p/2)$。第四阶累积量为 $[\psi_3(k)-\psi_3(k+M)]/16$，这里 $\psi_3$ 是三级 polygamma；由整数递推，该差为 $6\sum_{h=0}^{M-1}(k+h)^{-4}$，非负且由固定的 $\psi_3(k)$ 控制。第四中心矩等于第四累积量加三倍方差的平方。这一恒等式可由中心化指数矩的对数 Taylor 展开到四阶直接得到。所以 $\mathbb E|Y-\mathbb EY|^4$ 对所有 $M$ 统一有界，且 $\log c_a$ 的确定性平移不影响中心矩。借 (155.2) 得
$$
\frac{\sum_{a=1}^d\mathbb E|Y_{a,j}-\mu_{a,j}|^4}{v_{d,j}^2}\le C_j\frac d{(d/(4k_j^2))^2}\to0.
$$
这就是相应独立非同分布序列的 Lyapunov 条件。于是每个 $j$ 的中心化和除以 $\sqrt{v_{d,j}}$ 后趋于标准高斯，同时各个 $j$ 的和在同一 QR 构造中独立，故联合趋于独立标准高斯。

最后传递到真实奇异值。每个 $P_d$ 仍右酉不变（最右因子为各向同性，确定标量不影响）。因此最大 $r$ 维奇异体积 $S_r(P_d)$ 与固定旗标体积的差，按第 153.2 节证明，具有与 $d,M_a,c_a$ 无关的指数型尾界（维数 $n,r$ 固定），$r=n$ 差恒为零。用 Borel–Cantelli 使差除以 $d$ 几乎必然趋零，使用统一紧性及 $v_{d,j}\ge d/(4k_j^2)$ 使相邻差额除以 $\sqrt{v_{d,j}}$ 依概率趋零。再由 $\log s_j(P_d)=S_j(P_d)-S_{j-1}(P_d)$，固定旗标的结论传递到真实奇异值，得 (155.3)、(155.4)。证毕。

## 155.3　大环境截断的 Ginibre 漂移与中心化误差

现在令 $M_a\to\infty$，$N_a=n+M_a$，取 $c_a=\sqrt{N_a}$。对单步而言，这个尺度使固定 $n$ 的截断矩阵元素方差接近一，而其 QR 对角平方 $N_a B_{a,j}$ 的极限分布可由 Beta 的 Gamma 比表示直接得到：设 $G_{k_j}\sim\operatorname{Gamma}(k_j,1)$、$H_M\sim\operatorname{Gamma}(M,1)$ 独立，则 $B\stackrel d=G_{k_j}/(G_{k_j}+H_M)$；$H_M/M\to1$ 依概率（均值 $M$、方差 $M$）。因为 $N_a/M_a\to1$，由 Slutsky 定理 $N_aB\Rightarrow G_{k_j}$。这给单步大环境与 Ginibre QR 增量的联系，但不直接允许对任意增长步数替换整串矩阵。

从 (155.1) 的精确参数，利用 $\psi(x)=\log x+o(1)$、$\psi_1(x)\to0$，对任意固定 $j$，
$$
\mu_{a,j}\to\tfrac12\psi(k_j),\qquad v_{a,j}\to\tfrac14\psi_1(k_j).
$$
故由 Cesàro 平均，$m_{d,j}/d$ 与 $v_{d,j}/d$ 分别趋于这两个 Ginibre 常数，(155.3) 因而给长乘积的 Ginibre 型 Lyapunov 指数。可是 $\sqrt d$ 波动尺度上的中心必须更仔细处理：使用 digamma 的首阶 Stirling 展开 $\psi(u)=\log u-1/(2u)+O(u^{-2})$，且 $k_j+M_a=N_a-j+1$，得到
$$
\mu_{a,j}-\tfrac12\psi(k_j)
=\tfrac12[\log N_a-\psi(N_a-j+1)]=\frac{j-1/2}{2N_a}+O(N_a^{-2}).
\tag{155.5}
$$
这一展开来自 $\log(N_a-j+1)=\log N_a-(j-1)/N_a+O(N_a^{-2})$、$(N_a-j+1)^{-1}=N_a^{-1}+O(N_a^{-2})$。若 $\sum_{a\le d} N_a^{-1}=o(\sqrt d)$，则中心 $m_{d,j}$ 与 $d\psi(k_j)/2$ 的差除以 $\sqrt d$ 趋零，所以可在 (155.4) 中直接使用固定 Ginibre 中心和如上的线性增长方差。若环境扩大较慢，就不能保证这一替换，尽管确定漂移的平均值已趋于所需指数。

## 155.4　固定截断参数时的大偏差斜率区间

取 $M_a=M$、$c_a=1$，令最大 $r$ 维奇异体积对数为 $S_{r,d}=\sum_{j=1}^r\log s_j(P_d)$。由 (154.3) 与独立 Beta 旗标增量，对 $p>-2$，固定 $r$ 体积的指数矩等于 $\exp(d\Lambda_{r,M}(p))$，其中
$$
\Lambda_{r,M}(p)=\sum_{k=n-r+1}^n\left[\log\frac{\Gamma(k+p/2)}{\Gamma(k)}+\log\frac{\Gamma(k+M)}{\Gamma(k+M+p/2)}\right].
\tag{155.6}
$$

**命题 155.2（截断乘积的最大体积大偏差率）。** 对固定 $p>-2$，
$$
\lim_d d^{-1}\log\mathbb E e^{p S_{r,d}}=\Lambda_{r,M}(p).
$$
定义 $\mu=\Lambda_{r,M}'(0)$、$\ell=\lim_{p\downarrow-2}\Lambda_{r,M}'(p)$。对任意 $\ell<x<0$，存在唯一 $p_x>-2$ 使 $\Lambda_{r,M}'(p_x)=x$，并记 $I(x)=p_xx-\Lambda_{r,M}(p_x)$。当 $\mu<x<0$ 时，
$$
\lim_d d^{-1}\log\Pr(S_{r,d}/d\ge x)=-I(x),
\tag{155.7}
$$
当 $\ell<x<\mu$ 时，同样有 $\lim_d d^{-1}\log\Pr(S_{r,d}/d\le x)=-I(x)$。

**证明。** 由于乘积右酉不变，使用第 153.3 节同样的独立 Haar 方向比较：以 $B_{n,r}$ 的精确正、负矩给出真实最大奇异体积与固定旗标体积的指数矩比的严格正有限上、下常数，独立于 $d$。将固定旗标的精确式代入即得对数指数矩增长。

由 (155.6)，导数为 $\frac12\sum_{k=n-r+1}^n[\psi(k+p/2)-\psi(k+M+p/2)]$，等于 $-\frac12\sum_k\sum_{h=0}^{M-1}(k+p/2+h)^{-1}$。它严格为负、严格递增，并在 $p\to\infty$ 时趋零。因此其值域为 $(\ell,0)$，具有上述唯一逆参数。在 $x>\mu$ 时 $p_x>0$，在 $x<\mu$ 时 $p_x<0$。现在第 153.4 节的倾斜证明逐步适用：指数 Markov 给尾部上界；给定任何值域内 $y$，按参数 $p_y$ 指数倾斜，由 $\Lambda_{r,M}(p_y\pm h)$ 的局部可微性得到新测度在 $y$ 邻域集中；逆倾斜得原测度局部概率的指数下界 $-I(y)$（窗口半宽趋零）。右尾取 $y>x$ 再令 $y\downarrow x$，左尾取 $y<x$ 再令 $y\uparrow x$，利用 $I$ 连续性给精确尾率。证毕。

由于每个截断块范数不超过一，$S_{r,d}\le0$ 是确定性约束；因此不能把该速率公式推广到正 $x$。在 $x=0$ 边界或深左尾 $x\le\ell$ 的情况，本章没有断言一般速率公式（$r=n$ 时 $\ell=-\infty$）。该边界现象与标准复 Ginibre 因子允许任意大的奇异值、上端斜率趋于无穷具有本质差异。

## 习题

[查看本章题解](SOLUTIONS.md#第一百五十五章)

<div data-mb-exercise="ch155-ex01">

**习题 155.1。** 设 $n=1,c_a=1$，$M_a$ 依次交替取一与二。求偶数步数 $d$ 对应累积均值、累积方差，并给出 (155.3)、(155.4) 此时的结论。

</div>

<div data-mb-exercise="ch155-ex02">

**习题 155.2。** 证明任意 $k,M$ 为正整数时，$Y=\frac12\log\operatorname{Beta}(k,M)$ 的第四阶累积量非负且统一有界，并计算 $M=1$ 时的第四中心矩。

</div>

<div data-mb-exercise="ch155-ex03">

**习题 155.3。** 取 $M_a=a$、$c_a=\sqrt{n+M_a}$。证明第 155.3 节的中心替换条件成立，给出用标准 Ginibre 固定中心表示的 $\sqrt d$ 联合 CLT。

</div>

<div data-mb-exercise="ch155-ex04">

**习题 155.4。** 仍取 $c_a=\sqrt{n+M_a}$，但 $M_a=\lfloor\sqrt a\rfloor$。用 (155.5) 求相对于 Ginibre 中心的累计漂移除以 $\sqrt d$ 后的极限，说明为何此时直接使用 Ginibre 中心得到的高斯可能不是中心化的。

</div>

<div data-mb-exercise="ch155-ex05">

**习题 155.5。** 对 $n=1,M=1$ 的固定截断乘积，计算 $\Lambda_{1,1}(p)$、$\Lambda_{1,1}'(p)$ 及 $x<0$ 时的 $I(x)$，核对均值处的速率为零。

</div>
