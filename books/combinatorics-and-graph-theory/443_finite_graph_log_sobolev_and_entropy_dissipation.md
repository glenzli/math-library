# 第四百四十三章　有限图的对数 Sobolev 不等式与熵耗散：为何初始概率极小时也能获得有效混合界？

谱隙提供了控制方差与平方密度误差的基本工具，但对含有大量状态的图，从某个确定点出发的概率密度可能非常大：平稳概率为 $\pi(x)$ 时，初始平方误差大致为其倒数。相比之下，相对熵从同一初态得到的量仅为 $\log(1/\pi(x))$。如果可以直接证明相对熵沿随机游走快速下降，就可能把依赖最小平稳概率的混合估计改善为关于其对数的估计。本章研究一般有限可逆连续时间链中的熵耗散恒等式、对数 Sobolev 常数以及它与谱隙的关系。我们不仅给出定量衰减证明，还说明两种函数不等式常数为何不应混为一谈。

## 443.1 熵函数与相对密度

设有限状态集合 $V$（至少两点），概率 $\pi$ 全支撑。对非负函数 $g:V\to[0,\infty)$，定义

$$
 \operatorname{Ent}_\pi(g)
 =\sum_x\pi(x)g(x)\log g(x)-(\pi g)\log(\pi g),
 \qquad \pi g=\sum_x\pi(x)g(x).
 \tag{443.1}
$$

约定 $0\log0=0$；若 $g\equiv0$，熵为零。这里的对数取自然对数。由 $z\log z$ 凸性和 Jensen 不等式，$\operatorname{Ent}_\pi(g)\ge0$，且当且仅当 $g$ 为常数时等号成立。熵是一次齐次函数：

$$
 \operatorname{Ent}_\pi(cg)=c\operatorname{Ent}_\pi(g)\qquad(c\ge0),
$$

因为乘常数产生的两项比例因子 $c(\pi g)\log c$ 相互抵消。

若 $\mu$ 是另一概率分布、$h(x)=\mu(x)/\pi(x)$，则 $\pi h=1$，相对熵为

$$
 D(\mu\Vert\pi)=\operatorname{Ent}_\pi(h)
 =\sum_x\mu(x)\log\frac{\mu(x)}{\pi(x)}.
$$

在确定初态 $x$，密度为 $\mathbf1_{\{x\}}/\pi(x)$，初始相对熵恰为 $\log(1/\pi(x))$。与第 430 章中的初始平方密度误差 $1/\pi(x)-1$ 相比，这是数量级上不同的量。

## 443.2 连续时间可逆链的熵导数

设 $Q$ 是第 435 章所述有限不可约可逆连续时间生成元，平稳概率为 $\pi$，转移半群 $K_t=e^{tQ}$。记

$$
 \mathcal E(f,g)=-\langle f,Qg\rangle_\pi
 =\tfrac12\sum_{x,y}\pi(x)q_{xy}(f(x)-f(y))(g(x)-g(y)).
 \tag{443.2}
$$

第二式利用了详细平衡与行和零；这里对角差为零，所以非负的非对角速率是能量的实际贡献项。

给定初始概率 $\mu_0$，令 $\mu_t=\mu_0K_t$，$h_t(x)=\mu_t(x)/\pi(x)$。由详细平衡可知 $K_t$ 在 $\pi$ 内积下自伴，所以密度作为列函数满足

$$
 h_t=K_t h_0,\qquad \frac{d}{dt}h_t=Qh_t,\qquad \pi h_t=1.
$$

对 $t>0$，$h_t$ 处处正：由均匀化过程，任意正速率路径的有限长度在任意正时间内都有正概率被完成，因而不可约性使 $K_t(x,y)>0$。这避免了求导时的 $\log0$ 问题。

**定理（熵耗散）。** 对 $t>0$，有

$$
 \frac{d}{dt}\operatorname{Ent}_\pi(h_t)
 =-\mathcal E(h_t,\log h_t).
 \tag{443.3}
$$

**证明。** 对每项 $\pi(x)h_t(x)\log h_t(x)$ 求导，由 $\pi h_t'=0$ 消去 $\sum_x\pi(x)h_t'(x)$，得到 $\langle Qh_t,\log h_t\rangle_\pi$。由 $Q$ 自伴与式 (443.2)，恰为右端。对每对状态，$(h_t(x)-h_t(y))(\log h_t(x)-\log h_t(y))\ge0$，故耗散非负，熵随时间不增。

更强的标量不等式是

$$
 (a-b)(\log a-\log b)\ge4(\sqrt a-\sqrt b)^2,\qquad a,b>0.
 \tag{443.4}
$$

不妨令 $a\ge b$。由 Cauchy–Schwarz 积分形式，

$$
 \left(\int_b^a s^{-1/2}ds\right)^2
 \le(a-b)\int_b^a s^{-1}ds,
$$

两边分别就是式 (443.4) 右端和左端。将它逐项应用于式 (443.2) 给 $\mathcal E(h,\log h)\ge4\mathcal E(\sqrt h,\sqrt h)$。这样，控制平方根函数的 Dirichlet 能量也能控制相对熵的瞬时衰减。

## 443.3 对数 Sobolev 常数

采用以下归一化：若正数 $\alpha$ 满足对于所有实函数 $f$，

$$
 \operatorname{Ent}_\pi(f^2)\le\frac2\alpha\mathcal E(f,f),
 \tag{443.5}
$$

便称其为一个合法的对数 Sobolev 常数。最大的合法值记为 $\alpha_{\mathrm{LS}}$。因为 $||f(x)|-|f(y)||\le|f(x)-f(y)|$，只对非负实函数验证此不等式已经足够。下面证明有限不可约链的常数确为正，并将其与谱隙 $\gamma>0$ 比较。

第 435.3 节的谱隙变分公式为

$$
 \gamma=\min_{\operatorname{Var}_\pi f>0}
 \frac{\mathcal E(f,f)}{\operatorname{Var}_\pi f},\qquad
 \operatorname{Var}_\pi f=\pi(f^2)-(\pi f)^2.
$$

**命题。** 写 $\pi_{\min}=\min_x\pi(x)$，则

$$
 \frac{\gamma}{2(1+\log(1/\sqrt{\pi_{\min}}))}
 \le \alpha_{\mathrm{LS}}\le\gamma.
 \tag{443.6}
$$

**下界证明。** 取非负函数 $f$，非零时由齐次性可归一化为 $\pi(f^2)=1$。因此 $f(x)\le M=1/\sqrt{\pi_{\min}}$，且 $\pi f\in[0,1]$。对 $0\le u\le M$ 定义 $\psi(u)=u^2\log u^2-u^2+1$，零点处连续赋值 $\psi(0)=1$。对 $u>0$，有 $\psi(1)=\psi'(1)=0$，$\psi''(u)=4(1+\log u)\le4(1+\log M)$。沿从 1 到 $u>0$ 的线段应用 Taylor 积分余项（核为非负），再在 $u=0$ 取连续极限，得到

$$
 \psi(u)\le 2(1+\log M)(u-1)^2.
$$

由归一化，

$$
 \begin{aligned}
 \operatorname{Ent}_\pi(f^2)
 &=\pi\bigl(f^2\log f^2-f^2+1\bigr)\\
 &\le2(1+\log M)\pi((f-1)^2)\\
 &=4(1+\log M)(1-\pi f)\\
 &\le4(1+\log M)(1-(\pi f)^2)\\
 &\le\frac{4(1+\log M)}{\gamma}\mathcal E(f,f).
 \end{aligned}
$$

这里用了 $0\le\pi f\le1$ 以及 $\pi(f^2)=1$。将结果换成式 (443.5) 的归一化，就得所述下界。$f\equiv0$ 的情况直接成立，其他带符号函数由取绝对值处理。

**上界证明。** 取零均值非零函数 $v$，令 $f_\varepsilon=1+\varepsilon v$，当实数 $\varepsilon$ 足够小时处处正。有限状态下逐点 Taylor 展开，$\pi v=0$ 给

$$
 \begin{aligned}
 f_\varepsilon^2&=1+2\varepsilon v+\varepsilon^2v^2,\qquad
 \pi f_\varepsilon^2=1+\varepsilon^2\pi v^2,\\
 \pi(f_\varepsilon^2\log f_\varepsilon^2)
 &=3\varepsilon^2\pi v^2+O(\varepsilon^3),\\
 \operatorname{Ent}_\pi(f_\varepsilon^2)&=2\varepsilon^2\pi v^2+O(\varepsilon^3).
 \end{aligned}
$$

而常数项不贡献 Dirichlet 能量，$\mathcal E(f_\varepsilon,f_\varepsilon)=\varepsilon^2\mathcal E(v,v)$。代入式 (443.5)，除以 $\varepsilon^2$ 后令 $\varepsilon\to0$，得到 $\pi v^2\le\mathcal E(v,v)/\alpha$。取 $v$ 为对应谱隙的特征函数即得 $\alpha\le\gamma$，对所有合法值成立。

式 (443.6) 中下界严格为正，但它可能随着 $\pi_{\min}$ 变小而变弱。谱隙只控制方差，不能一般保证对数 Sobolev 常数恰与其相等；乘积空间上的直接计算往往可以得到更好的常数。

## 443.4 从函数不等式推出熵快速混合

令 $\alpha$ 为任一合法的式 (443.5) 常数。取 $f=\sqrt{h_t}$，熵耗散公式与式 (443.4) 给

$$
 \begin{aligned}
 -\frac{d}{dt}\operatorname{Ent}_\pi(h_t)
 &=\mathcal E(h_t,\log h_t)\\
 &\ge4\mathcal E(\sqrt{h_t},\sqrt{h_t})\\
 &\ge2\alpha\operatorname{Ent}_\pi(h_t).
 \end{aligned}
$$

因此 $e^{2\alpha t}\operatorname{Ent}_\pi(h_t)$ 对 $t>0$ 非增。因 $h_t$ 在 $t=0$ 连续，$z\log z$ 也在 $z=0$ 连续，得对所有 $t\ge0$，

$$
 D(\mu_t\Vert\pi)\le e^{-2\alpha t}D(\mu_0\Vert\pi).
 \tag{443.7}
$$

接下来用第 304 章有限概率空间的 Pinsker 不等式把相对熵换为总变差。这里回顾其简洁推导：令 $A=\{x:\mu(x)\ge\pi(x)\}$，$p=\mu(A),q=\pi(A)$，则总变差为 $p-q$。若 $p=q$ 则结论平凡；否则 $0<q<1$。在集合 $A$ 与补集内分别应用 $\varphi(z)=z\log z$ 的 Jensen 不等式，得到

$$
 D(\mu\Vert\pi)\ge p\log(p/q)+(1-p)\log((1-p)/(1-q)).
$$

对固定 $q$，右侧作为 $p$ 的函数在 $p=q$ 处值和一阶导数均为零，二阶导数 $1/p+1/(1-p)\ge4$。所以它至少为 $2(p-q)^2$；端点 $p=0,1$ 由连续性处理。因此

$$
 \|\mu-\pi\|_{\mathrm{TV}}\le\sqrt{D(\mu\Vert\pi)/2}.
$$

将初始状态取为点质量 $\delta_x$，式 (443.7) 给

$$
 d(t)=\max_x\|\delta_xK_t-\pi\|_{\mathrm{TV}}
 \le \sqrt{\tfrac12\log(1/\pi_{\min})}\,e^{-\alpha t}.
 \tag{443.8}
$$

若要求 $d(t)\le\eta$，其中 $0<\eta<1$，只需

$$
 t\ge\max\left(0,\frac1\alpha
 \log\frac{\sqrt{\tfrac12\log(1/\pi_{\min})}}{\eta}\right).
 \tag{443.9}
$$

与第 435.3 节谱界形式比较，初始规模系数由 $\sqrt{\pi_{\min}^{-1}-1}/2$ 换成 $\sqrt{\log(1/\pi_{\min})/2}$，这可能显著减小充分时间；但衰减率从谱隙 $\gamma$ 换成了可能更小的 $\alpha$。因此要获得实际改进，需要对 $\alpha$ 作好的估计，而不是直接断言熵法永远优于谱法。

## 443.5 修正对数 Sobolev 的区别

若对一切严格正密度 $h$（$\pi h=1$）直接给出

$$
 \operatorname{Ent}_\pi(h)\le\frac1\beta\mathcal E(h,\log h),
 \qquad \beta>0,
 \tag{443.10}
$$

这称为修正对数 Sobolev 型不等式（采用此处归一化）。由式 (443.3) 得相对熵以速率至少 $\beta$ 衰减，即 $D(\mu_t\Vert\pi)\le e^{-\beta t}D(\mu_0\Vert\pi)$。因此它直接刻画熵耗散，而普通对数 Sobolev 通过平方根能量间接控制它。由式 (443.4) 和式 (443.5) 可知若普通常数为 $\alpha$，则修正常数至少可取 $\beta=2\alpha$；反向一般不能从这些推导直接得到。

对零均值非零函数 $v$，令 $h=1+\varepsilon v$。当 $\varepsilon$ 足够小，$h>0,\pi h=1$。Taylor 展开给 $\operatorname{Ent}_\pi(h)=\varepsilon^2\pi v^2/2+O(\varepsilon^3)$，而 $\log h=\varepsilon v+O(\varepsilon^2)$，所以 $\mathcal E(h,\log h)=\varepsilon^2\mathcal E(v,v)+O(\varepsilon^3)$。若式 (443.10) 成立，令 $\varepsilon\to0$ 得 $\beta\le2\gamma$。这里的因子二源于具体定义归一化，阅读其他文献时必须先弄清其不等式形式，而不能直接比较常数符号。

## 习题

<div data-mb-exercise="ch443-ex01">

在有四个状态且平稳分布均匀的有限链中，从确定初态出发，计算初始相对熵与初始 $\chi^2$ 距离。说明这两个量的规模差异在 $N$ 个等可能状态时如何变化。

</div>

<div data-mb-exercise="ch443-ex02">

若有限不可约可逆连续时间链的 $\pi_{\min}=1/16$，并已获得对数 Sobolev 常数 $\alpha=1/4$，求用式 (443.8) 保证总变差小于或等于 $1/4$ 的充分时间（可保留对数表达）。

</div>

<div data-mb-exercise="ch443-ex03">

给某有限链平稳最小概率为 $1/100$、谱隙 $\gamma=1/2$。由式 (443.6) 给出对数 Sobolev 常数的上下界，并写出由下界能保证的相对熵指数衰减率。

</div>

<div data-mb-exercise="ch443-ex04">

验证对于 $a=9,b=4$，式 (443.4) 左端为 $5\log(9/4)$，右端为 4，并利用导数或积分不等式直接证明该数值满足要求。说明何时标量不等式达到等号。

</div>

<div data-mb-exercise="ch443-ex05">

设当前分布与平稳分布的相对熵至多 $1/50$。用 Pinsker 给总变差上界；若此链满足修正对数 Sobolev 常数 $\beta=1$，给出再运行 $\log4$ 个时间单位后总变差的上界。

</div>
