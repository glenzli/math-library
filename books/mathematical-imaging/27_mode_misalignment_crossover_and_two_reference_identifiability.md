# 第二十七章　模态中心偏了一点，系统会不会把偏心误以为两个光点

上章的模态计数之所以能测到很小的间距，是因为一个恰好对准的单点不会让非零模态亮起来。若模态基准本身错开，哪怕只有一个点，那些通道也会响。这个问题不总能靠多收光子解决：单一基准连两种物理位置给出同一计数分布的情况都存在。我们先把这种歧义精确算出来，再比较固定失配与失配随间距一起缩小的两种极限，并说明第二个已知基准能多提供什么。

## 27.1　一个基准只看到两段距离的平方

保留上一章等亮、不相干和高斯响应的假设。设真实几何中点是 $c$，间距 $d\ge0$，模态基准中心是 $b$，偏移为 $\Delta=c-b$。定义 $\operatorname{Pois}_\lambda(n)=e^{-\lambda}\lambda^n/n!$。由 (26.3)，每个模态编号的分布现在是
$$
 p_n(\Delta,d)
  =\frac12\big[\operatorname{Pois}_{\lambda_+}(n)
                  +\operatorname{Pois}_{\lambda_-}(n)\big],\qquad
 \lambda_\pm=\frac{(\Delta\pm d/2)^2}{4\sigma^2}.
 \tag{27.1}
$$
测量结果是模态编号，不是光学相位；基准两侧有符号的位移被平方。因此误差不能简单看成「把上一章的 Poisson 均值移一点」，因为现在一般是两个不同均值的混合。

**命题 27.1（单基准的精确歧义）。** 给定 $\sigma,b$，完整模态分布能识别 $\{\lambda_+,\lambda_-\}$，或者等价地识别无序非负对 $\{|\Delta|,d/2\}$，但不能普遍分辨哪个数是偏心、哪个数是半间距，也看不见 $\Delta$ 的符号。

**证明。** 模态编号 $J$ 的均值 $\bar\lambda=(\lambda_++\lambda_-)/2$；由全方差公式，
$$
 \operatorname{Var}J-\bar\lambda=\frac14(\lambda_+-\lambda_-)^2 .
$$
所以前两个矩已经恢复了无序均值对，反之该均值对定义整个混合。将均值各自乘以 $4\sigma^2$ 后开非负平方根，得到 $\{|\Delta|+d/2,\ \big||\Delta|-d/2\big|\}$；对这两数再取和差的一半，即可恢复 $\max(|\Delta|,d/2)$ 与 $\min(|\Delta|,d/2)$。对调两者或反转 $\Delta$ 都不改变 (27.1)。$\square$

例如一个偏离基准 $a$ 的单点（$d=0,\ |\Delta|=a$），和两个围绕基准对称、间距为 $2a$ 的点，给完全相同的 Poisson 模态计数。换一个已知基准则有办法破除这项歧义。若 $b_1\ne b_2$，模式均值 $\mu_1,\mu_2$ 满足
$$
 4\sigma^2\mu_j=(c-b_j)^2+d^2/4,\qquad
 c=\frac{4\sigma^2(\mu_1-\mu_2)-b_1^2+b_2^2}{2(b_2-b_1)}.
 \tag{27.2}
$$
再把 $c$ 送回任一均值，得到 $d^2$，并用 $d\ge0$ 消除符号。这个论证是理想分布的全局可辨识性，不自动给出小样本时低方差的估计量。特别是用经验均值估平方间距，噪声可能使代入值变成负数。

## 27.2　固定失配：小间距的信息重新降成二次

以下先把 $\Delta$ 当成已知常数，只对 $d$ 微分。这和同时拟合中点的 Fisher 信息不是同一回事。

**定理 27.2（固定非零偏移的小间距信息）。** 对每个固定 $\Delta\ne0$，模式编号读出的 Fisher 信息满足
$$
 \mathcal I_{\rm mode}(d\mid\Delta)
   = \frac{d^2}{16}
          \left(\frac{1}{\sigma^2\Delta^2}+\frac{2}{\sigma^4}\right)
       +o(d^2)\qquad(d\downarrow0).
 \tag{27.3}
$$
**证明。** 写 $F_n(s)=\operatorname{Pois}_{s^2/(4\sigma^2)}(n)$，在 $s=\Delta$ 附近对称展开：
$$
 p_n(d)=F_n(\Delta)+\frac{d^2}{8}F_n''(\Delta)+O_n(d^4),
 \qquad
 p_n'(d)=\frac d4 F_n''(\Delta)+O_n(d^3).
$$
要对所有 $n$ 求和，不能只用逐项展开。固定 $\Delta\ne0$ 后，足够小的 $d$ 使两 Poisson 均值都约束在一个正紧区间 $[\lambda_{\min},\lambda_{\max}]$。从 Poisson 公式，$F_n$ 及指定有限阶导数可用 $C(1+n)^m\lambda_{\max}^n/n!$ 控制；而 $p_n\ge c\lambda_{\min}^n/n!$。利用 $p_n'(d)=[F_n'(\Delta+d/2)-F_n'(\Delta-d/2)]/4$，可把 $(p_n'/d)^2/p_n$ 支配在 $C(1+n)^{2m}(\lambda_{\max}^2/\lambda_{\min})^n/n!$，可求和。因此
$$
 \lim_{d\downarrow0}\frac{\mathcal I_{\rm mode}(d\mid\Delta)}{d^2}
 =\frac1{16}\sum_n\frac{F_n''(\Delta)^2}{F_n(\Delta)} .
$$
设 $\lambda=\Delta^2/(4\sigma^2)$，用 $C_1=n-\lambda,\ C_2=(n-\lambda)^2-n$，并记 $\lambda',\lambda''$ 是对位移 $s$ 的导数、取在 $s=\Delta$。两次求导给
$$
 F_n''/F_n=(\lambda''/\lambda)C_1
                    +((\lambda')^2/\lambda^2)C_2.
$$
Poisson 矩给 $\mathbb EC_1^2=\lambda,\ \mathbb EC_1C_2=0,\ \mathbb EC_2^2=2\lambda^2$。平方平均即 $(\lambda'')^2/\lambda+2(\lambda')^4/\lambda^2=1/(\sigma^2\Delta^2)+2/\sigma^4$，证毕。$\square$

公式里的 $1/\Delta^2$ 不意味着让失配小一点就能无限增加信息；这个展开是先固定非零 $\Delta$ 后让 $d$ 趋零，不是在 $\Delta=0$ 附近一致成立。对精确对准的情形，上一章给 $1/(4\sigma^2)$，不能从 (27.3) 中令 $\Delta=0$ 得到它。

## 27.3　偏移与间距同阶时，暗通道的极限怎样变化

**定理 27.3（小失配的联合尺度）。** 沿 $\Delta=\gamma d$、$d\downarrow0$，$|\gamma|<\infty$ 固定，在每一点计算的是**保持该点的 $\Delta$ 不动**的间距 Fisher 信息，则
$$
 \mathcal I_{\rm mode}(d\mid\Delta)\ \longrightarrow\
             \frac{1}{4\sigma^2(1+4\gamma^2)}.
 \tag{27.4}
$$
它不是对轨迹 $d\mapsto(\gamma d,d)$ 的全导数。二元「$J=0$ 或 $J>0$」测量给出同一个极限。

**证明。** 记 $\mu=(\Delta^2+d^2/4)/(4\sigma^2)$，此时 $\lambda_\pm=O(d^2)$ 且 $\lambda_\pm'=O(d)$。$p_1=\mu+O(d^4)$，$\partial_d p_1=\partial_d\mu+O(d^3)=d/(8\sigma^2)+O(d^3)$。所以 $n=1$ 项的极限就是 (27.4)，而 $n=0$ 项因 $p_0\to1$、$p_0'=O(d)$ 而趋零。

高模态的和同样趋零。按来源标签用 Cauchy–Schwarz 将混合的信息上界为两个条件和的均值。对每个 Poisson 来源，$\lambda'^2=\lambda/(4\sigma^2)$，它在 $n\ge2$ 的信息和至多
$$
 \frac{1}{4\sigma^2\lambda}\,
       \mathbb E_\lambda[(J-\lambda)^2\,\mathbf 1_{\{J\ge2\}}]
       = O(\lambda) .
$$
例如 $J^2\mathbf 1_{\{J\ge2\}}\le 2J(J-1)$，而 $\mathbb E J(J-1)=\lambda^2$；另加的 $\lambda^2$ 项也同阶。遇到 $\lambda=0$ 时这些高模态概率和对 $d$ 的一阶导都为零，按支持内信息解释。最后二元非零概率也是 $\mu+O(d^4)$，导数为 $\mu'+O(d^3)$，故保持同一个 $n=1$ 主项。$\square$

精确对准 $\gamma=0$ 时保留全部信息；若失配等于半间距，$\gamma=1/2$，主项便只剩一半。这是明知偏移值的条件信息。若偏移也未知，$p_1$ 的领先项只依赖 $\Delta^2+d^2/4$，单基准的两个未知参数不会因为出现一个暗通道就同时变得可测；(27.2) 给出了为什么改换基准是实质性的新观测。

## 习题

<div data-mb-exercise="ch27-ex01">

**27.1　一组完全一样的模态直方图。** 以 $\sigma=1,b=0$，比较 $(c,d)=(2,2)$ 和 $(1,4)$。写两组 Poisson 均值，核对模态分布是否一样，再举出其中一组在反射下的另一个等价参数。

</div>

<div data-mb-exercise="ch27-ex02">

**27.2　两个左右参考读数，怎样得到中点和间距。** 取 $b_1=-h,b_2=h$、$h>0$，用 $\mu_1,\mu_2$ 化简 (27.2) 与 $d^2$ 的公式。若两个批次的光子数相同，给利用样本均值估 $c$ 的方差公式，并说明增大 $h$ 的同时哪些噪声量也可能改变。

</div>

<div data-mb-exercise="ch27-ex03">

**27.3　两个 Poisson 导数为什么没有交叉信息。** 在 $J\sim\operatorname{Pois}_\lambda$ 下，证明 (27.3) 计算中 $C_1,C_2$ 的三个二阶矩，再核对固定 $\Delta$ 的 Fisher 信息系数。

</div>

<div data-mb-exercise="ch27-ex04">

**27.4　相同的二元读出，在三种对准精度下还剩多少信息。** 对 $\gamma=0,1/2,1$ 求 (27.4) 对精确对准值的比。解释 $\gamma=1/2$ 恰有一个源落在基准上，为什么另一个源仍能把条件信息削掉一半。

</div>

<div data-mb-exercise="ch27-ex05">

**27.5　把两个参数都当作未知，领先的 Fisher 矩阵满秩吗？** 对坐标顺序 $(\Delta,d)$，沿 $\Delta=\gamma d$ 写出联合 Fisher 矩阵的极限，利用 $\mu$ 的梯度和高模态的尾界。若 $\gamma\ne0$，将未知偏移作为干扰参数时，为什么不能从 (27.4) 直接宣称还保留一个正的领先间距信息？

</div>

[查看习题解答](SOLUTIONS.md#第二十七章)
