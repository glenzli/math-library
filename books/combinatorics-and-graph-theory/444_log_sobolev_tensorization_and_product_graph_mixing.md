# 第四百四十四章　熵张量化、两点最优常数与乘积图混合：怎样把小系统的函数不等式扩展到巨大状态空间？

上一章建立了对数 Sobolev 常数与相对熵衰减的关系，却尚未说明在巨大状态空间上怎样有效求得这种常数。对由许多独立坐标构成的乘积图，直接使用最小平稳概率和谱隙的通用下界通常代价很大，因为最小概率会随坐标数指数级缩小。熵的一个重要性质是，它可以被各个坐标条件熵的和控制；而单坐标更新动力学的 Dirichlet 能量也能按坐标拆分。将这两种结构合并，我们可以把小空间上已知的对数 Sobolev 常数直接提升到大乘积空间，并精确计算一个超立方体连续时间更新模型的混合尺度。

## 444.1 两个坐标的熵分解与凸性

令 $(X,Y)$ 服从乘积概率 $\pi_X\otimes\pi_Y$，两个状态空间有限且概率均全支撑。给非负函数 $g(x,y)$，设 $m(x)=\mathbb E_Yg(x,Y)$。由熵定义，拆开和式直接得到链式分解

$$
 \operatorname{Ent}_{X,Y}(g)
 =\mathbb E_X \operatorname{Ent}_Y(g(x,\cdot))
   +\operatorname{Ent}_X(m).
 \tag{444.1}
$$

证明是将第一项写作 $\mathbb E_{X,Y}(g\log g)-\mathbb E_X(m\log m)$，第二项写作 $\mathbb E_X(m\log m)-(\mathbb E_Xm)\log(\mathbb E_Xm)$，中间项消去且 $\mathbb E_Xm=\mathbb E_{X,Y}g$。

为了将最后一个熵项按 $Y$ 分解，还需要证明对任意有限概率 $\pi$，函数泛函 $g\mapsto\operatorname{Ent}_\pi(g)$ 在非负函数锥上凸。对两份非负函数 $g,h$ 及 $\lambda\in[0,1]$，令 $m_g=\pi g,m_h=\pi h$。每个坐标考虑二变量函数

$$
 \Phi(a,b)=a\log(a/b),\qquad a\ge0,b>0.
$$

它联合凸。事实上写 $b=\lambda b_1+(1-\lambda)b_2>0$，则

$$
 \frac{\lambda a_1+(1-\lambda)a_2}{b}
 =\frac{\lambda b_1}{b}\frac{a_1}{b_1}
   +\frac{(1-\lambda)b_2}{b}\frac{a_2}{b_2}.
$$

由 $z\log z$ 凸性将两侧施加该函数再乘 $b$，得到 $\Phi(\lambda a_1+(1-\lambda)a_2,b)\le\lambda\Phi(a_1,b_1)+(1-\lambda)\Phi(a_2,b_2)$。对每个坐标取两份 $(a_i,b_i)=(g(x),m_g),(h(x),m_h)$，再以 $\pi(x)$ 加权求和，便证明熵泛函凸。若某个均值为零，由概率全支撑知对应非负函数恒零，结论由一次齐次性或连续延拓成立。

由凸性和 Jensen 不等式，

$$
 \operatorname{Ent}_X\bigl(\mathbb E_Y g(\cdot,Y)\bigr)
 \le\mathbb E_Y\operatorname{Ent}_X(g(\cdot,y)).
$$

合并式 (444.1)，得到两个坐标的熵张量化不等式

$$
 \operatorname{Ent}_{X,Y}(g)
 \le\mathbb E_X\operatorname{Ent}_Y(g(x,\cdot))
 +\mathbb E_Y\operatorname{Ent}_X(g(\cdot,y)).
 \tag{444.2}
$$

对于 $d$ 个独立坐标，归纳地把前 $d-1$ 个坐标视为一个系统，最后一个坐标视为另一系统，再对固定最后坐标的前 $d-1$ 维函数应用归纳假设，得到

$$
 \boxed{\ \operatorname{Ent}_{\pi}(g)\le
 \sum_{i=1}^d\mathbb E_{\pi_{-i}}
       \operatorname{Ent}_{\pi_i}\bigl(g(x_{-i},\cdot)\bigr).\ }
 \tag{444.3}
$$

其中 $\pi=\bigotimes_i\pi_i$，$x_{-i}$ 表示除坐标 $i$ 外的其余坐标。外层期望对固定其他坐标的条件熵取平均。这是一个不等式而非所有函数都满足的等式；当函数具有适当乘积形式时，可以由熵的定义直接得到等号。

## 444.2 单坐标更新动力学的常数张量化

给有限不可约可逆单坐标链的生成元 $Q_i$，平稳概率 $\pi_i$，假设各状态空间均至少两点。以 $\overline Q_i$ 表示将 $Q_i$ 扩张到乘积空间上、只改变第 $i$ 个坐标的生成元。给常数 $r_i>0$，总生成元设为

$$
 Q=\sum_{i=1}^d r_i\overline Q_i.
 \tag{444.4}
$$

这是一个连续时间乘积更新链。每条非对角转移仅改变一个坐标，速率为该坐标对应速率乘 $r_i$。其乘积平稳性与详细平衡由每个坐标的详细平衡逐项验证；各单坐标链不可约、权重为正保证乘积链也不可约。

Dirichlet 能量按坐标精确分解：

$$
 \mathcal E(f,f)
 =\sum_{i=1}^d r_i\mathbb E_{\pi_{-i}}
       \mathcal E_i\bigl(f(x_{-i},\cdot),f(x_{-i},\cdot)\bigr).
 \tag{444.5}
$$

这只是把 $-\langle f,Qf\rangle_\pi$ 按生成元求和，再对固定其他坐标的函数计算相应内积。令 $\alpha_i>0$ 为第 $i$ 条单坐标链在第 443 章归一化下的最佳对数 Sobolev 常数。由式 (444.3)（取 $g=f^2$）及各坐标函数不等式，

$$
 \begin{aligned}
 \operatorname{Ent}_\pi(f^2)
 &\le\sum_{i=1}^d\frac2{\alpha_i}
  \mathbb E_{\pi_{-i}}\mathcal E_i(f,f)\\
 &\le\frac{2}{\min_i(r_i\alpha_i)}\mathcal E(f,f),
 \end{aligned}
$$

其中各 $\mathcal E_i$ 实际作用于固定其他坐标的切片函数。故乘积常数 $\alpha_{\mathrm{prod}}\ge\min_i r_i\alpha_i$。

反之，对任意 $i$，取 $f(x)=u(x_i)$ 仅依赖该坐标，乘积熵就等于单坐标熵，而全部其他坐标能量项为零，总能量等于 $r_i\mathcal E_i(u,u)$。若乘积不等式可以使用 $\alpha_{\mathrm{prod}}$，那么单坐标不等式就可以使用 $\alpha_{\mathrm{prod}}/r_i$。由 $\alpha_i$ 为最佳常数，必须有 $\alpha_{\mathrm{prod}}\le r_i\alpha_i$。对各 $i$ 取最小值得

$$
 \boxed{\ \alpha_{\mathrm{prod}}=\min_i r_i\alpha_i.\ }
 \tag{444.6}
$$

即使某坐标的最佳常数通过上确界而不是达到的极值定义，该证明也成立：可以先用所有小于最佳常数的合法值，取极限，或者将不等式按函数逐个取极限。精确常数由最慢的有效单坐标常数决定，而不是由乘积空间最小平稳概率直接决定。

## 444.3 两状态均匀重采的最优常数

单坐标空间 $\{-1,1\}$，平稳概率为均匀分布，生成元为

$$
 Q_0=\Pi_0-I,\qquad(\Pi_0 f)(x)=\tfrac12(f(-1)+f(1)).
$$

它可以解释为速率一的时钟到达时用独立均匀符号重采该坐标；真正改变符号的速率为 $1/2$。其 Dirichlet 能量为 $\mathcal E_0(f,f)=\operatorname{Var}(f)$，谱隙为一。我们证明最佳对数 Sobolev 常数恰为一，即

$$
 \operatorname{Ent}(f^2)\le2\operatorname{Var}(f).
 \tag{444.7}
$$

根据取绝对值和齐次性，只需验证 $f$ 两个取值 $a,b\ge0$，且 $(a^2+b^2)/2=1$。经交换两点可设 $a^2=1+z,b^2=1-z$，$0\le z\le1$。此时

$$
 \begin{aligned}
 \operatorname{Ent}(f^2)&=F(z)
 =\tfrac12\bigl[(1+z)\log(1+z)+(1-z)\log(1-z)\bigr],\\
 2\operatorname{Var}(f)&=\frac{(a-b)^2}{2}
 =1-\sqrt{1-z^2}=:H(z).
 \end{aligned}
$$

两个函数在 $z=0$ 都为零且一阶导数为零。在 $0\le z<1$ 有
$F''(z)=1/(1-z^2)$，$H''(z)=1/(1-z^2)^{3/2}$。显然 $F''(z)\le H''(z)$，从 0 分别积分两次得 $F(z)\le H(z)$，在 $z=1$ 用连续性延拓成立。带符号函数 $f$ 的能量不小于 $|f|$ 的能量，所以对所有实函数得出式 (444.7)。又第 443.3 节给普通常数上界 $\alpha_{\mathrm{LS}}\le\gamma=1$，结合合法常数一，得最优值正是一。

由于两点概率的偏置不同会改变能量与最优对数 Sobolev 常数，不应无条件把这一结论搬到非均匀两状态链。这里使用了均匀目标和速率一重采的精确定义。

## 444.4 连续时间超立方体混合尺度

考虑 $m$ 维超立方体 $V=\{-1,1\}^m$，均匀平稳分布。每个坐标有一个独立 Poisson 时钟，速率 $1/m$，时钟到达时重采该坐标为均匀符号。合起来是生成元 $Q=(1/m)\sum_{i=1}^m\overline Q_0$。总候选更新率为一，每次所选坐标均匀独立，因而也可理解为第 430.5 节的离散坐标重采游走在速率一 Poisson 时钟下的连续版本。

由式 (444.6)，

$$
 \alpha_{\mathrm{prod}}=1/m.
$$

最小平稳概率为 $2^{-m}$；如果只使用第 443.3 节的通用谱隙下界会损失规模因子，而这里得到精确常数。式 (443.8) 给

$$
 d(t)\le\sqrt{m\log2/2}\,e^{-t/m}.
 \tag{444.8}
$$

因此固定 $0<\eta<1$，当 $t\ge(m/2)\log m+cm$，且 $c$ 选为足够大的只依赖 $\eta$ 的常数时，总变差不超过 $\eta$。

下界从全 $+1$ 初态出发，令 $G(x)=\sum_i x_i$。每个坐标在时刻 $t$ 未被自己的速率 $1/m$ 时钟更新过的概率为 $e^{-t/m}$；已更新时最终值均匀，故 $\mathbb E G(X_t)=m e^{-t/m}=:a_t$。由于各坐标的时钟和重采符号独立，$X_t$ 的各坐标相互独立，于是 $\operatorname{Var}G(X_t)\le m$。在均匀平稳分布中均值为零、方差为 $m$。选事件 $G(x)\ge a_t/2$，由 Chebyshev 不等式分别估计时间 $t$ 分布和均匀分布，得到

$$
 d(t)\ge1-\frac{8m}{a_t^2}=1-\frac{8e^{2t/m}}{m}.
 \tag{444.9}
$$

当 $t=(m/2)\log m-cm$，这个下界等于 $1-8e^{-2c}$。因此对于每个固定 $0<\eta<1$，可取足够大常数 $c$ 使此时下界大于 $\eta$。综合上界，连续时间混合阈值为

$$
 t_{\mathrm{mix}}^{\mathrm{cont}}(\eta)=\frac m2\log m+O_\eta(m).
 \tag{444.10}
$$

它与第 430.5 节单步随机更新的离散模型有相同主要尺度。若改为每个坐标都以速率一更新，生成元整体乘以 $m$，所以真实时间尺度缩短至 $(\log m)/2+O_\eta(1)$。这不是算法突然更高效，而是每单位时间的候选更新总数从一变成了 $m$。

## 444.5 非均匀乘积与离散全坐标更新

若单坐标链各不相同，平稳概率 $\pi=\bigotimes_i\pi_i$，坐标生成元速率为 $r_i$。对确定初态 $x=(x_1,\ldots,x_d)$，初始相对熵为 $\sum_i\log(1/\pi_i(x_i))$。由精确张量化常数和式 (443.7) 得

$$
 D(\delta_xK_t\Vert\pi)\le
 e^{-2t\min_i r_i\alpha_i}\sum_i\log\frac1{\pi_i(x_i)}.
$$

当若干坐标的 $r_i\alpha_i$ 很小时，最小值可能决定主要速度，即使其他坐标混合很快。若每个坐标的生成元已知、初态为乘积，也可以用独立坐标的各自熵衰减直接求和，得到更细估计：

$$
 D(\delta_x K_t\Vert\pi)
 \le\sum_i e^{-2r_i\alpha_i t}\log\frac1{\pi_i(x_i)}.
 \tag{444.11}
$$

这是因为 $\overline Q_i$ 两两交换且各自只作用于第 $i$ 坐标，矩阵指数分解为坐标半群的乘积，初始乘积分布始终保持乘积形式；而相对熵对于乘积分布可加（将乘积密度的对数拆成对数和后逐项求和）。对非乘积初态，不能直接把其完整相对熵当成边际相对熵的和；式 (444.8) 则无须这样的独立性前提。

类似地如果是离散时间各坐标同时且独立更新，并且初始分布为乘积，可以直接分析单坐标的离散熵衰减后加总。但不能把式 (444.6) 中针对 Dirichlet 生成元之和的定理，未经证明地搬用于乘积转移矩阵或其他非单坐标更新核。这两类动力学拥有不同的时间组织与能量表达。

## 习题

<div data-mb-exercise="ch444-ex01">

给两份独立均匀 $\pm1$ 坐标，非负函数 $g$ 只取决于第一坐标且取值不恒定。证明式 (444.2) 对此函数取得等号，并说明为什么第二坐标的条件熵为零。

</div>

<div data-mb-exercise="ch444-ex02">

给两坐标可逆连续时间链的对数 Sobolev 最优常数分别为 $2,1/3$，在乘积链中把对应生成元分别乘以速率 $1/4,3$ 再相加。求乘积最优常数，并计算交换两个速率后新的常数。

</div>

<div data-mb-exercise="ch444-ex03">

对于第 444.3 节两点均匀链，取函数值 $a=\sqrt{3/2},b=\sqrt{1/2}$。直接求 $\operatorname{Ent}(f^2)$ 和 $2\operatorname{Var}(f)$ 的表达式，并利用已证明的标量函数不等式验证此例。

</div>

<div data-mb-exercise="ch444-ex04">

对 $m=100$ 维超立方体坐标时钟速率 $1/m$ 的链，使用式 (444.8) 给总变差不超过 $1/4$ 的充分时间。若将每个坐标时钟改成速率 1，充分时间变为多少？

</div>

<div data-mb-exercise="ch444-ex05">

两个独立均匀两点坐标分别以速率 $1$ 与 $2$ 重采。从确定初态出发，分别用式 (444.11) 和仅使用乘积最优常数的通用相对熵界给时刻 $t>0$ 的上界，并比较这两个表达式。

</div>
