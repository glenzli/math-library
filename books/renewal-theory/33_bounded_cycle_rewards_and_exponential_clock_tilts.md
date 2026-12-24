# 第三十三章　有界再生周期报酬的指数时钟与联合倾斜

每完成一次操作可能同时消耗一段时间并获得若干产出。若较长周期往往产出也多，仅分析次数的偏差就不能准确描述单位时间总产量的罕见波动。上一章通过反演等待均值计算更新次数的固定比例偏差；本章转向带有相关周期报酬的模型，用一个按真实时间校准指数权重的方程求长期对数矩母函数，并证明由联合倾斜得到的局部大偏差速率。

## 33.1 以完成的周期为报酬计数单位

令 $(X_i,R_i)$ 独立同分布，允许每对内部有关联；假设 $0<a\le X_i\le b<\infty$、$|R_i|\le K<\infty$ 几乎必然。定义 $S_n=\sum_{i\le n}X_i$、$U_n=\sum_{i\le n}R_i$ 及 $N(t)=\max\{n:S_n\le t\}$，累计报酬为
$$
 A(t)=U_{N(t)} .
$$
只对已经完成的周期计入报酬；未完成周期即使已经开始，暂时不计。正常长期报酬率由更新报酬强大数律给出 $\rho=\mathbb ER_1/\mathbb EX_1$。

**定义 33.1（报酬的指数时钟）。** 对每个实数 $\theta$，令 $\lambda(\theta)$ 为下面的根：
$$
 \mathbb E\exp(\theta R_1-\lambda(\theta)X_1)=1.
 \tag{33.1}
$$

**命题 33.2（唯一根和导数）。** 对每个实 $\theta$，方程（33.1）有唯一实根，且 $\lambda(0)=0$。令 $P_\theta$ 为单段周期的倾斜分布
$$
 dP_\theta(x,r)=\exp(\theta r-\lambda(\theta)x)\,dP(x,r),
$$
则
$$
 \lambda'(\theta)=\frac{\mathbb E_\theta R_1}{\mathbb E_\theta X_1},
 \qquad
 \lambda''(\theta)=
 \frac{\mathbb E_\theta(R_1-\lambda'(\theta)X_1)^2}{\mathbb E_\theta X_1}.
 \tag{33.2}
$$
因而 $\lambda$ 是凸函数，且 $\lambda'(0)=\rho$。若不存在常数 $c$ 使 $R_1=cX_1$ 几乎必然，则 $\lambda''(\theta)>0$ 对所有 $\theta$ 成立。

**证明。** 固定 $\theta$ 后，方程左侧是关于 $\lambda$ 的连续严格递减函数；由于 $X_1\ge a>0$、$|R_1|\le K$，当 $\lambda\to+\infty$ 时趋零，当 $\lambda\to-\infty$ 时趋无穷大，故有唯一根。$\theta=0$ 时根显然为零。指数矩可在两个参数中微分，且根上的 $\lambda$ 偏导为 $-\mathbb E_\theta X_1<0$，隐函数定理给光滑性。一阶微分（33.1）得 $\mathbb E_\theta(R_1-\lambda' X_1)=0$，二阶微分得 $\mathbb E_\theta[(R_1-\lambda'X_1)^2-\lambda''X_1]=0$，两式整理便是（33.2）。倾斜密度严格正，故二阶分子为零恰当 $R_1=\lambda'X_1$ 几乎必然；在假设排除这一比例关系时严格正。

## 33.2 为什么根就是每单位时间的对数矩母函数

令 $\tau_t=N(t)+1=\inf\{n\ge1:S_n>t\}$。虽然 $N(t)$ 一般不是相对于逐周期揭晓信息的停时，$\tau_t$ 却是首次越界的停时；而且 $\tau_t\le\lfloor t/a\rfloor+1$。这一点让指数鞅可以合法地在其处取值。

**定理 33.3（报酬累计的指数矩精确阶）。** 对任意实 $\theta$，设 $L_\theta=|\theta|K+|\lambda(\theta)|b$，则每个 $t\ge0$ 满足
$$
 e^{-L_\theta}e^{\lambda(\theta)t}
 \le \mathbb E e^{\theta A(t)}
 \le e^{L_\theta}e^{\lambda(\theta)t}.
 \tag{33.3}
$$
特别，
$$
 \lim_{t\to\infty}t^{-1}\log\mathbb E e^{\theta A(t)}=\lambda(\theta).
$$

**证明。** 对周期信息过滤，设指数过程
$$
 M_n=\exp(\theta U_n-\lambda(\theta)S_n),\qquad M_0=1.
$$
由各段独立和（33.1），它是非负均值一鞅。越界停时 $\tau_t$ 有确定上界，故有界停时定理给 $\mathbb EM_{\tau_t}=1$（也可直接按有限个停时事件展开）。由于 $A(t)=U_{\tau_t}-R_{\tau_t}$，有恒等式
$$
 e^{\theta A(t)-\lambda(\theta)t}
 =M_{\tau_t}\exp[-\theta R_{\tau_t}
      +\lambda(\theta)(S_{\tau_t}-t)] .
$$
最后一段报酬绝对值至多 $K$，越界量满足 $0<S_{\tau_t}-t\le b$，所以第二个因子落在 $[e^{-L_\theta},e^{L_\theta}]$。取期望并用均值一，得到（33.3）；取对数除以 $t$ 即知极限。

这个推导既允许整数等待，也允许连续等待；关键是周期长度下界给有界停时、上界给受控越界，而不是等待分布是否有密度。若报酬改成部分周期内不断积累，必须先检查最后未完成段误差是否同样受控。

## 33.3 倾斜后的典型报酬率给出局部大偏差

定义凸共轭
$$
 I_R(r)=\sup_{\gamma\in\mathbb R}\{\gamma r-\lambda(\gamma)\}.
$$

**定理 33.4（倾斜导数范围内的局部指数）。** 对任意 $\theta\in\mathbb R$，令 $r=\lambda'(\theta)$。则
$$
 \begin{aligned}
 \lim_{\epsilon\downarrow0}\limsup_{t\to\infty}
 t^{-1}\log P(|A(t)/t-r|<\epsilon)&=-I_R(r),\\
 \lim_{\epsilon\downarrow0}\liminf_{t\to\infty}
 t^{-1}\log P(|A(t)/t-r|<\epsilon)&=-I_R(r),
 \end{aligned}
 \tag{33.4}
$$
且 $I_R(r)=\theta r-\lambda(\theta)$。如果 $\theta>0$，则
$$
 P(A(t)/t\ge r)\le e^{L_\theta}e^{-tI_R(r)};
 \tag{33.5}
$$
若 $\theta<0$，同样的界适用于 $A(t)/t\le r$。

**证明。** 凸性给对任意 $\gamma$，$\lambda(\gamma)\ge\lambda(\theta)+r(\gamma-\theta)$，所以共轭在 $\theta$ 处取到最大，$I_R(r)=\theta r-\lambda(\theta)$。在局部事件上，$e^{\theta A(t)}\ge e^{t(\theta r-|\theta|\epsilon)}$。把该量与定理 33.3 的指数矩上界比较，得对数上极限不超过 $-I_R(r)+|\theta|\epsilon$。单侧事件当符号与方向一致时可取 $\epsilon=0$，得到（33.5）。

为证明下界，在倾斜单段规律 $P_\theta$ 下重新独立生成各个周期。记该无限序列的乘积概率为 $\mathbb P_\theta$。在事件 $\{\tau_t=n\}$ 上，所观察的停时记录是前 $n$ 个周期的函数（包含最后越界周期）；其原分布相对于倾斜分布的密度比为 $M_n^{-1}$。因为 $\tau_t$ 有确定有限上界，逐个 $n$ 求和可得到对任何停时记录事件 $B$ 的公式
$$
 P(B)=\mathbb E_\theta[\mathbf1_B M_{\tau_t}^{-1}].
$$
在局部事件 $B=\{|A(t)/t-r|<\epsilon\}$ 上，
$$
 M_{\tau_t}^{-1}
 =e^{-\theta A(t)+\lambda(\theta)t}
   e^{-\theta R_{\tau_t}+\lambda(\theta)(S_{\tau_t}-t)}
 \ge e^{-t(I_R(r)+|\theta|\epsilon)-L_\theta}.
$$
而在倾斜分布下，周期仍独立、长度有正下界；强大数律分别给两个和的每段均值，再以 $N(t)/t\to1/\mathbb E_\theta X_1$ 换时钟，得 $A(t)/t\to\mathbb E_\theta R_1/\mathbb E_\theta X_1=r$ 几乎必然。故每个固定 $\epsilon>0$ 的 $B$ 在倾斜分布下概率趋一。代回给对数下极限至少 $-I_R(r)-|\theta|\epsilon$。最后令 $\epsilon\downarrow0$，得到两式。

定理给的是可由有限倾斜参数达到的内部速率处的局部指数，并没有直接声称所有边界速率处都有同样的大偏差下界；若某个速率只在 $\theta\to\infty$ 才达到，还需辨认边界事件。

## 33.4 两个特别情形的检验

**例题 33.5（定长周期的单次报酬）。** 若 $X_1=1$，报酬 $R_1$ 为成功率 $p\in(0,1)$ 的 Bernoulli 变量，方程（33.1）化为
$$
 \lambda(\theta)=\log(1-p+pe^\theta).
$$
它的导数值域是 $(0,1)$，共轭为 $I_R(r)=r\log(r/p)+(1-r)\log((1-r)/(1-p))$。由于 $N(t)=\lfloor t\rfloor$，这是按真实时间换算的独立 Bernoulli 和速率；它与上一章计算双点等待的相对熵形式吻合，但此处概率参数来自报酬本身。

**例题 33.6（相关报酬可以消去时间波动）。** 若 $R_1=cX_1$ 几乎必然，则（33.1）唯一根为 $\lambda(\theta)=c\theta$；在所有路径上 $A(t)=cS_{N(t)}$，且 $|A(t)-ct|\le|c|b$，所以报酬率几乎确定地接近 $c$。尽管更新次数的波动可能明显，产出率并没有相同的波动。这是（33.2）的二阶导数为零的边界情形。

**命题 33.7（计数时钟与等待共轭一致）。** 在[上一章](32_bounded_renewal_counts_and_cramer_inversion.md)的非恒定有界等待模型里，取 $R_1=1$，则 $\lambda$ 满足 $\theta+\Lambda(-\lambda(\theta))=0$。对每个可行内部速率 $r\in(1/b,1/a)$，
$$
 I_R(r)=rI(1/r).
$$

**证明。** 由于 $R_1=1$，方程（33.1）正给 $\theta=-\Lambda(-\lambda)$。因为 $X>0$ 有上下界，$\Lambda$ 严格递增且从负无穷走到正无穷，所以 $\lambda$ 随 $\theta$ 遍历全部实数。令 $\beta=-\lambda$，则共轭为
$$
 \sup_{\theta}\{\theta r-\lambda(\theta)\}
 =\sup_{\beta}\{-r\Lambda(\beta)+\beta\}
 =r\sup_{\beta}\{\beta/r-\Lambda(\beta)\},
$$
即为上一章的速率 $rI(1/r)$。

## 33.5 小结：倾斜的目标是报酬率而非单段报酬

周期等待和报酬的联合指数矩根给出真实时间下的长期对数矩母函数，根的导数正是倾斜后的报酬率。利用首次越过时间的有界停时，指数矩和密度转换都可精确控制，继而得到内部局部大偏差。等待与报酬的相关性被保留在联合倾斜中；若二者严格成比例，长期报酬率甚至没有实质波动，不能从计数偏差直接推断产出偏差。

## 习题

[查看本章题解](SOLUTIONS.md#第三十三章)

<div data-mb-exercise="ch33-ex01">

**练习 33.1。** 若 $X=2$ 恒定，$R$ 为成功率 $p=1/2$ 的 Bernoulli 变量，求 $\lambda(\theta)$、$\lambda'(0)$、$\lambda''(0)$，解释时间尺度上的因子。

</div>

<div data-mb-exercise="ch33-ex02">

**练习 33.2。** 若周期 $(X,R)$ 等概率取 $(1,0),(2,1)$，计算 $\rho$、$\lambda''(0)$。已知 $\mathbb EX=3/2$，直接用（33.2）验证。

</div>

<div data-mb-exercise="ch33-ex03">

**练习 33.3。** 对例题 33.5 取 $p=1/3$，给出内部报酬率 $r=1/2$ 的倾斜参数与局部速率。

</div>

<div data-mb-exercise="ch33-ex04">

**练习 33.4。** 每个周期报酬为等待长度的三倍。证明对任意 $\theta$，$\lambda(\theta)=3\theta$、$I_R(r)$ 在 $r=3$ 处为零而其他处为无穷大，并说明与路径上的有界越界误差怎样对应。

</div>

<div data-mb-exercise="ch33-ex05">

**练习 33.5。** 对例题 32.5 的双点等待，令每轮报酬为一。写出根方程并求 $\lambda(\theta)$ 的显式实数式（先令 $z=e^{-\lambda}$），验证 $\lambda(0)=0$ 和平均速率。

</div>
