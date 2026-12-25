# 第三十四章　速度扩散回到 Maxwell 分布时，相对熵为什么也按指数衰减

第二章用熵极值刻画 Maxwell 分布；第三十、三十一章则研究了动理 Ornstein–Uhlenbeck（简称 OU）过程的转移核与谱。在速度空间本身，摩擦与速度扩散恰好相互平衡，产生 Gaussian 不变分布。速度分布远离平衡时，不必先把它线性化成一个小扰动，仍可用相对熵描述收敛。本章引入相对 Fisher 信息，通过 OU 半群自身证明 Gaussian 对数 Sobolev 不等式，再导出一个对任意有限相对熵初态都成立、且不能普遍改进的衰减率。

## 34.1　Gaussian 测度下的半群和熵耗散

令 $\gamma_d$ 是 $\mathbb R^d$ 上标准 Gaussian 概率测度，密度为 $(2\pi)^{-d/2}e^{-|v|^2/2}$。无量纲速度 OU 过程满足
$$
 dV_t=-V_tdt+\sqrt2\,dW_t .
$$
其转移核为 Mehler 公式：给定 $V_0=v$，
$V_t=e^{-t}v+\sqrt{1-e^{-2t}}Z$，其中 $Z$ 服从 $\gamma_d$。对有界可测函数定义
$$
 P_tg(v)=\int g(e^{-t}v+\sqrt{1-e^{-2t}}z)\,d\gamma_d(z).
 \tag{34.1}
$$
独立 Gaussian 线性组合给 $P_{t+s}=P_tP_s$，并且若 $V_0\sim\gamma_d$，则 $V_t\sim\gamma_d$。此平稳联合向量 $(V_0,V_t)$ 的两个边际相同、交叉协方差为 $e^{-t}I_d$；交换两个分量后联合 Gaussian 法不变，所以 $P_t$ 在 $\gamma_d$ 下自伴。若初始分布相对于 $\gamma_d$ 的密度为 $f$，则末态相对密度为 $P_tf$。

生成元为 $L=\Delta_v-v\cdot\nabla_v$。Gaussian 分部积分给
$$
 \int h\,Lg\,d\gamma_d=-\int\nabla h\cdot\nabla g\,d\gamma_d .
 \tag{34.2}
$$
例如对光滑有界且导数有界的 $g,h$，先对有紧支撑的测试函数积分，再用截断函数放大积分区域；Gaussian 尾部使截断误差趋零。当 $f>0$、$\int f\,d\gamma_d=1$ 时，定义
$$
 \mathcal H(f)=\int f\log f\,d\gamma_d,\qquad
 \mathcal I(f)=\int\frac{|\nabla f|^2}{f}\,d\gamma_d.
 \tag{34.3}
$$
前者即相对于 $\gamma_d$ 的相对熵，后者为相对 Fisher 信息。对一般非负密度约定 $0\log0=0$，而 $\mathcal H$ 可为正无穷。由凸性及均值一，$\mathcal H(f)\ge0$。

**命题 34.1（熵耗散恒等式）。** 设 $f$ 光滑，$0<c\le f\le C$，一、二阶导数有界，且积分为一。令 $f_t=P_tf$。则
$$
 \frac{d}{dt}\mathcal H(f_t)=-\mathcal I(f_t).
 \tag{34.4}
$$

**证明。** Mehler 公式给 $\partial_tf_t=Lf_t$；例如对所给初态可通过对 Gaussian 核求导及 Gaussian 分部积分验证，也可用 OU 生成元。所给上下界沿半群保留，导数有界；时间导数的 $v$ 线性增长由 Gaussian 尾控制。在积分下微分并用 (34.2)，得
$$
 \frac{d}{dt}\mathcal H(f_t)
 =\int (1+\log f_t)Lf_t\,d\gamma_d
 =-\int \nabla\log f_t\cdot\nabla f_t\,d\gamma_d.
$$
这正是 (34.4)。证毕。

## 34.2　由半群推导对数 Sobolev 不等式

**定理 34.2（Gaussian 对数 Sobolev 不等式）。** 对命题 34.1 的密度有
$$
 \mathcal H(f)\le\tfrac12\mathcal I(f).
 \tag{34.5}
$$

**证明。** 对 (34.1) 求梯度得 $\nabla P_tf=e^{-t}P_t(\nabla f)$。在转移概率空间中用带权 Cauchy 不等式，
$$
 |P_t(\nabla f)|^2
 \le(P_tf)P_t\left(\frac{|\nabla f|^2}{f}\right).
$$
再由 $\gamma_d$ 的不变性积分，
$$
 \mathcal I(P_tf)\le e^{-2t}\mathcal I(f).
 \tag{34.6}
$$
对每个固定 $v$，由 $f$ 有界连续及 (34.1) 可得 $P_tf(v)\to\int f\,d\gamma_d=1$；统一上下界给 $\mathcal H(P_tf)\to0$（支配收敛）。积分 (34.4) 因此得到
$$
 \mathcal H(f)=\int_0^\infty\mathcal I(P_tf)\,dt
       \le\int_0^\infty e^{-2t}\mathcal I(f)\,dt
       =\tfrac12\mathcal I(f).
$$
证毕。

若写 $f=g^2/\int g^2d\gamma_d$，且光滑 $g$ 为正、上下有界，导数有界，则 (34.5) 等价于
$\int g^2\log(g^2/\int g^2d\gamma_d)d\gamma_d\le2\int|\nabla g|^2d\gamma_d$。
这就是常数为 $2$ 的平方函数形式。两种形式中的系数不同，但都来自同一梯度恒等式。

## 34.3　有限相对熵初态的尖锐衰减

**定理 34.3（OU 相对熵收缩）。** 对任意满足 $f\ge0$、$\int f\,d\gamma_d=1$、$\mathcal H(f)<\infty$ 的密度，均有
$$
 \mathcal H(P_tf)\le e^{-2t}\mathcal H(f),\qquad t\ge0 .
 \tag{34.7}
$$
且对所有这类密度成立的乘法常数不能小于 $e^{-2t}$。

**证明。** 先在命题 34.1 的条件下，由 (34.4)、(34.5) 得
$\frac d{dt}\mathcal H(P_tf)\le-2\mathcal H(P_tf)$，乘以 $e^{2t}$ 积分即得结论。

一般初态可作如下逼近。先将 $f$ 截在区间 $[1/n,n]$，再归一化得 $f^{(n)}$。它们在 $L^1(\gamma_d)$ 中趋于 $f$，相对熵亦收敛：归一化因子趋一，而截断的 $x\log x$ 由 $|f\log f|$ 加一个绝对常数控制，利用有限相对熵即可支配收敛。固定 $n$ 后用 $P_\delta f^{(n)}$ 平滑；Gaussian 核保证 $\delta>0$ 时光滑、各阶导数有界、仍有正上下界。随 $\delta\downarrow0$，在 $L^1(\gamma_d)$ 中趋回 $f^{(n)}$：对有界连续函数由 (34.1) 和支配收敛成立，再用这类函数在 $L^1(\gamma_d)$ 中稠密，以及 $\|P_tu\|_1\le\|u\|_1$ 延拓。因为 $x\log x$ 在固定正上下界区间 Lipschitz，熵也收敛。故可选择 $\delta_n\downarrow0$ 得光滑正密度序列 $g_n$，使 $g_n\to f$ 且 $\mathcal H(g_n)\to\mathcal H(f)$。$P_tg_n\to P_tf$ 于 $L^1$；熵的下半连续性（取达到下极限的子列，再取几乎处处收敛子列，对 $x\log x+1/e\ge0$ 用 Fatou）推出 (34.7)。

尖锐性取均值平移 Gaussian $N(m,I_d)$。其相对密度
$f_m(v)=e^{m\cdot v-|m|^2/2}$ 与熵为 $\mathcal H(f_m)=|m|^2/2$。由转移核，末态为 $N(e^{-t}m,I_d)$，熵恰等于 $e^{-2t}|m|^2/2$。任意 $m\ne0$ 即给等号。证毕。

**例题 34.4（只改变一维温度）。** 若初态是 $N(0,r)$，$r>0$，直接对 Gaussian 密度比积分得
$$
 \mathcal H=\tfrac12(r-1-\log r).
$$
在 OU 流下 $r_t=1+(r-1)e^{-2t}$，故 $\mathcal H_t=\tfrac12(r_t-1-\log r_t)$。当 $r\ne1$，长时熵为 $(r-1)^2e^{-4t}/4+O(e^{-6t})$。均值已为零、只有二阶矩偏离平衡的 Gaussian 族上，熵会更快消失；但这不意味着任意零均值密度都具有同一个全时全局熵收缩常数。尖锐的普遍收缩率由允许均值偏移的分布给出。

若速度方程使用有量纲摩擦率 $\lambda>0$ 与平衡温度参数 $T>0$，即 $dV_t=-\lambda V_tdt+\sqrt{2\lambda T}dW_t$，变量 $V/\sqrt T$ 和时间 $\lambda t$ 把它化为本章形式。这时相对于 $N(0,TI_d)$ 的熵以 $e^{-2\lambda t}$ 上界收缩。

## 习题

<div data-mb-exercise="ch34-ex01">

**练习 34.1。** 由标准 Gaussian 向量的联合协方差，验证 $P_t$ 的不变性、自伴性和半群关系；解释这一点为什么允许把同一个 $P_t$ 作用在相对密度上。

</div>

<div data-mb-exercise="ch34-ex02">

**练习 34.2。** 对均值平移 Gaussian 密度 $f_m$，直接求 $\mathcal H(f_m)$ 与 $\mathcal I(f_m)$，验证其满足形式 (34.5) 的等号，随后求 $\mathcal H(P_tf_m)$。

</div>

<div data-mb-exercise="ch34-ex03">

**练习 34.3。** 在一维温度例题中计算相对 Fisher 信息 $\mathcal I$ 与 $\frac d{dt}\mathcal H_t$，验证熵耗散恒等式，并由 Taylor 展开核对熵的长时衰减阶。

</div>

<div data-mb-exercise="ch34-ex04">

**练习 34.4。** 在光滑有界函数 $h$、$\int h\,d\gamma_d=0$、导数有界的情形，对 $f=1+\varepsilon h$ 使用 (34.5) 并令 $\varepsilon\to0$，证明 Gaussian Poincaré 不等式 $\int h^2d\gamma_d\le\int|\nabla h|^2d\gamma_d$。

</div>

<div data-mb-exercise="ch34-ex05">

**练习 34.5。** 对摩擦率 $\lambda$ 与温度参数 $T$ 的 OU 方程，写出相对密度熵的耗散公式（用原变量 $v$ 的梯度），并证明其衰减率 $2\lambda$ 在允许均值偏移时尖锐。

</div>
