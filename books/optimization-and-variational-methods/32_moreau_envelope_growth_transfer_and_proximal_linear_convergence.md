# 第三十二章　二次增长如何穿过 Moreau 包络，并使近端迭代线性收敛

上一章在一般闭凸函数上建立二次增长、次梯度误差界及近端残差界的等价。现在以二次增长为出发点，先研究对任意给定尺度 $\tau$ 的 Moreau 包络如何平滑原目标、同时保留定量增长；再证明近端点法到最优解集合的几何收缩，并区分解集不唯一时的距离收敛和整个迭代序列的收敛。

## 32.1　Moreau 包络的定义与梯度

延续上一章假设：$f$ 真闭凸，最小值 $f_*$ 有限且解集 $S$ 非空。固定 $\tau>0$，定义有限值的 Moreau 包络
$$
 F_\tau(x)=\min_z\{f(z)+\tfrac1{2\tau}\|z-x\|^2\}
          =f(P_\tau x)+\tfrac1{2\tau}\|x-P_\tau x\|^2.
 \tag{32.1}
$$
它为凸函数：取两个输入各自的唯一近端点，按凸组合生成候选近端点，利用 $(z,x)\mapsto f(z)+\|z-x\|^2/(2\tau)$ 的联合凸性给对应的包络凸性。又 $F_\tau(x)\ge f_*$；若 $x\in S$，取 $z=x$ 得等号；若 $F_\tau(x)=f_*$，其两项非负差 $f(P_\tau x)-f_*$ 与 $\|x-P_\tau x\|^2/(2\tau)$ 都必须为零，因此 $x=P_\tau x\in S$。所以包络的最小值与解集分别是 $f_*,S$。

**引理 32.1（近端残差与包络光滑性）。** 近端映射和残差映射均满足
$$
 \begin{aligned}
 \|P_\tau x-P_\tau y\|^2
 &\le\langle P_\tau x-P_\tau y,x-y\rangle,\\
 \|(I-P_\tau)x-(I-P_\tau)y\|^2
 &\le\langle (I-P_\tau)x-(I-P_\tau)y,x-y\rangle .
 \end{aligned}
 \tag{32.2}
$$
而 $F_\tau$ 为 $C^1$，且
$$
 \nabla F_\tau(x)=\frac{x-P_\tau x}{\tau},\qquad
 \|\nabla F_\tau(x)-\nabla F_\tau(y)\|\le\frac1\tau\|x-y\|.
 \tag{32.3}
$$

**证明。** 记 $z=P_\tau x,w=P_\tau y$，由 (31.2) 有 $(x-z)/\tau\in\partial f(z)$、$(y-w)/\tau\in\partial f(w)$。两个凸次梯度不等式相加给次微分的单调性
$\langle(x-z)-(y-w),z-w\rangle\ge0$，即 (32.2) 第一条。再写 $h=x-y$、$d=z-w$，第一条给 $\langle d,h\rangle\ge\|d\|^2$，因此
$$
 \|h-d\|^2=\|h\|^2-2\langle d,h\rangle+\|d\|^2
 \le\|h\|^2-\langle d,h\rangle=\langle h-d,h\rangle,
$$
即第二条。两式各自用 Cauchy–Schwarz 即给非扩张性。

为验证包络梯度，在 $x+h$ 处用 $z=P_\tau x$ 作候选，展开二次项，得到
$$
 F_\tau(x+h)\le F_\tau(x)+\frac1\tau\langle x-P_\tau x,h\rangle
                            +\frac1{2\tau}\|h\|^2.
$$
反过来，在 $x$ 处用 $P_\tau(x+h)$ 作候选，得到
$$
 F_\tau(x+h)\ge F_\tau(x)+\frac1\tau
  \langle x+h-P_\tau(x+h),h\rangle-\frac1{2\tau}\|h\|^2.
$$
由残差的非扩张性，后式的线性内积与前式线性内积相差至多 $\|h\|^2/\tau$。两边合并表明 $F_\tau$ 在每个 $x$ 的 Fréchet 导数为 $(x-P_\tau x)/\tau$，余项为 $O(\|h\|^2)$。再由残差非扩张性给梯度 Lipschitz 性，即 (32.3)；梯度连续故为 $C^1$。证毕。

此处的平滑不需要原函数可微；例如原函数的折角在包络中可以转化为一段有限曲率。光滑性常数 $1/\tau$ 与二次增长常数是两个不同的量，后者在下一节给出。

## 32.2　二次增长的精确常数传递

**定理 32.2（包络的二次增长传递）。** 若
$$
 f(z)-f_*\ge\frac\mu2 d(z,S)^2 \quad(\mu>0)
$$
对所有 $z$ 成立，则对所有 $x$，
$$
 \frac{\mu}{2(1+\tau\mu)}d(x,S)^2
 \le F_\tau(x)-f_*
 \le\frac1{2\tau}d(x,S)^2.
 \tag{32.4}
$$
反过来，若 $F_\tau$ 对解集 $S$ 满足二次增长（某个正常数），则原函数也满足同一常数的二次增长。

**证明。** 对任意候选 $z$，令 $a=d(z,S)$、$b=\|x-z\|$。由三角不等式，$d(x,S)\le a+b$，因此 Cauchy–Schwarz 给
$$
 (a+b)^2
 \le(\mu a^2+\tau^{-1}b^2)(\mu^{-1}+\tau).
$$
结合原函数增长假设，
$$
 f(z)-f_*+\tfrac1{2\tau}\|x-z\|^2
 \ge \tfrac12(\mu a^2+\tau^{-1}b^2)
 \ge\frac{\mu\,d(x,S)^2}{2(1+\tau\mu)}.
$$
对 $z$ 取下确界给下界。若取 $s$ 为 $x$ 的最近解（$s\in S$），包络候选值为 $f_*+d(x,S)^2/(2\tau)$，给上界。反方向由 $F_\tau(x)\le f(x)$（在 $f(x)<\infty$ 时取候选 $z=x$，在无穷处显然），且两个函数最小值相同，故包络下界自动成为原目标下界。证毕。

传递常数在一般类中不可提升：若 $f(x)=a x^2/2$、$a>0$，则 $S=\{0\}$，最佳增长常数为 $a$。直接计算 $P_\tau x=x/(1+\tau a)$ 及 $F_\tau(x)=ax^2/[2(1+\tau a)]$，因而 (32.4) 的下界恰为等式。这里“精确常数传递”指统一下界的最优性，不代表每个给定凸函数的包络最佳常数都相同。

## 32.3　近端点迭代的距离与目标误差收缩

固定 $\tau>0$，从任意 $x_0\in\mathbb R^n$ 出发做近端点迭代
$$
 x_{k+1}=P_\tau x_k.
 \tag{32.5}
$$
当 $s\in S$，$x_{k+1}$ 的次梯度 $(x_k-x_{k+1})/\tau$ 对 $s$ 给出
$$
 f(x_{k+1})-f_*\le
  \tau^{-1}\langle x_k-x_{k+1},x_{k+1}-s\rangle.
$$
用三点平方恒等式重写，得到基本估计
$$
 \begin{aligned}
 2\tau(f(x_{k+1})-f_*)
 &+\|x_{k+1}-s\|^2+\|x_k-x_{k+1}\|^2\\
 &\le\|x_k-s\|^2 .
 \end{aligned}
 \tag{32.6}
$$
其中各项都非负。这比只用迭代固定点的非扩张性给的距离不增估计更强。

**定理 32.3（二次增长下的近端收敛）。** 假设原函数具有 (31.3) 的常数 $\mu>0$，则
$$
 \begin{aligned}
 d(x_k,S)^2&\le(1+\tau\mu)^{-k}d(x_0,S)^2,\\
 f(x_{k+1})-f_*&\le\frac{d(x_0,S)^2}{2\tau}
                      (1+\tau\mu)^{-k}\quad(k\ge0).
 \end{aligned}
 \tag{32.7}
$$
并且整个迭代序列收敛到某个 $x_\infty\in S$。

**证明。** 在 (32.6) 取 $s_k$ 为当前 $x_k$ 到 $S$ 的最近点。则右侧为 $d(x_k,S)^2$、左侧平方距离至少为 $d(x_{k+1},S)^2$。使用二次增长控制第一项：
$$
 (1+\tau\mu)d(x_{k+1},S)^2+\|x_k-x_{k+1}\|^2
 \le d(x_k,S)^2.
 \tag{32.8}
$$
丢去非负步长平方并归纳即第一式。再回到 (32.6)，只保留目标差项，有 $f(x_{k+1})-f_*\le d(x_k,S)^2/(2\tau)$，使用第一式即第二式。

令 $q=(1+\tau\mu)^{-1/2}<1$。由 (32.8)，$\|x_{k+1}-x_k\|\le d(x_k,S)\le q^k d(x_0,S)$。这些步长的和有限，所以 $(x_k)$ 是 Cauchy 序列，在 $\mathbb R^n$ 收敛到 $x_\infty$。由于距离 $d(x_k,S)\to0$ 且 $S$ 闭，极限属于 $S$。证毕。

该证明没有使用任何关于 $f$ 严格凸的假设，也没有声明极限必为原初值向解集的欧氏最近点。二次增长允许最优解集合包含整个线段、仿射空间或其它闭凸集合；这里只确定所得极限属于解集。

## 32.4　把近端迭代看成包络梯度下降

由 (32.3)，(32.5) 恰等于
$$
 x_{k+1}=x_k-\tau\nabla F_\tau(x_k).
$$
若包络满足 (32.4) 的下界 $\mu_\tau/2$，其中 $\mu_\tau=\mu/(1+\tau\mu)>0$，则可以从凸性得到 $\nabla F_\tau$ 的另一种全局证书。

**推论 32.4（包络的梯度平方误差界）。** 对所有 $x$，
$$
 \|\nabla F_\tau(x)\|^2\ge
       \frac{\mu_\tau}{2}\big(F_\tau(x)-f_*\big).
 \tag{32.9}
$$
并且近端迭代的包络目标满足
$$
 F_\tau(x_{k+1})-f_*
 \le\left(1-\frac{\tau\mu_\tau}{4}\right)
              (F_\tau(x_k)-f_*).
 \tag{32.10}
$$

**证明。** 记 $G=F_\tau(x)-f_*\ge0$。若 $G=0$，(32.9) 显然。否则取 $s\in S$ 为最近解。包络凸性给 $G\le\langle\nabla F_\tau(x),x-s\rangle\le\|\nabla F_\tau(x)\|d(x,S)$。增长界 $G\ge(\mu_\tau/2)d(x,S)^2$ 给 $d(x,S)\le\sqrt{2G/\mu_\tau}$；合并、平方并除以正数 $G$，得 (32.9)。

由于 $F_\tau$ 梯度为 $1/\tau$-Lipschitz，沿线段积分可得
$$
 F_\tau(x+h)\le F_\tau(x)+\langle\nabla F_\tau(x),h\rangle
                                      +\|h\|^2/(2\tau).
$$
取 $h=-\tau\nabla F_\tau(x)$ 得 $F_\tau(x+h)\le F_\tau(x)-(\tau/2)\|\nabla F_\tau(x)\|^2$，再用 (32.9) 给 (32.10)。证毕。

(32.10) 是包络作为光滑目标的梯度下降证书，与 (32.7) 原始目标差及距离证书并不相同。它指出了二次增长如何在平滑后转化成类似 PL 条件的梯度控制：并不需要声称包络强凸。一般而言这些推出的线性速率仍可能保守，例如单点二次函数的近端迭代可直接算出更快的距离比例。

## 习题

<div data-mb-exercise="ch32-ex01">

**32.1　多解二次函数的包络。** 取 $f(x,y)=\tfrac a2x^2$（$a>0$），求 $P_\tau$、$F_\tau$、包络最佳二次增长常数，判断其是否强凸。

</div>

<div data-mb-exercise="ch32-ex02">

**32.2　近端点法的精确距离。** 对 $f(x)=ax^2/2$，写出 $k$ 步迭代的真实距离平方比例，并与 (32.7) 的一般上界比较。

</div>

<div data-mb-exercise="ch32-ex03">

**32.3　凸集距离的包络。** 取上一章练习31.4的凸指示函数 $f=\iota_C$，求 $F_\tau$。证明它的最佳二次增长常数为 $1/\tau$（当 $C\ne\mathbb R^n$），比较 (32.4) 中原函数常数趋无穷时的下界。

</div>

<div data-mb-exercise="ch32-ex04">

**32.4　一个定量步数。** 假设已知 $\mu=2$、$\tau=1/2$、$d(x_0,S)=3$。由 (32.7)，至少多少步能保证 $d(x_k,S)\le3/8$？同一步 $k$ 的原目标差 $f(x_k)-f_*$ 可用什么数值上界？

</div>

<div data-mb-exercise="ch32-ex05">

**32.5　跨尺度比较。** 若 $0<\tau_1<\tau_2$，直接证明 $F_{\tau_2}(x)\le F_{\tau_1}(x)\le f(x)$，并计算定理32.2给出的两个包络增长常数的大小关系。增大 $\tau$ 是否会使这个统一的包络增长下界变强？

</div>

[查看本章题解](SOLUTIONS.md#第三十二章)
