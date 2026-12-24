# 第二十八章　游走回来无穷多次还是最终离开，由哪一段热核决定

把一个格点当成起点，观察随机游走每次跳离以后是否还会回来。无限格的一维、二维与三维在这一问题上存在真正区别：最近邻跳跃的规则看起来一样，但可供散开的空间大小不同，使回返机会的累积总量发生变化。上一章已经知道一单位质量在原点随时间以 $t^{-d/2}$ 衰减，本章把这个局部量在整个时间轴上积分，并利用强 Markov 性严格解释何时它代表无穷多次回返。随后引入质量参数，定量描述在临界二维中 Green 函数为何出现对数发散。

## 28.1　访问次数与占据时间

仍用第27章的连续时间游走，所有近邻边速率为 $\kappa$，总跳跃速率为 $a=2d\kappa$。无限时间内的原点总占据时间记为
$$
 V=\int_0^\infty \mathbf1_{\{X_t=0\}}\,dt,\qquad
 G_0(0)=\int_0^\infty p_t(0)\,dt .
 \tag{28.1}
$$
根据 Tonelli 定理，允许两边为无穷，有 $\mathbb EV=G_0(0)$。记由连续时间轨道在跳跃时刻抽取的离散链为 $Y_n$，即简单对称最近邻游走；驻留时间为独立的指数随机变量，均值为 $1/a$，并与整个离散方向序列独立。用
$$
 N=\sum_{n=0}^\infty\mathbf1_{\{Y_n=0\}}
$$
记包含起始访问在内的原点访问次数。令 $\mathfrak r=\Pr_0(\exists n\ge1:Y_n=0)$ 为离开后至少回返一次的概率。这一定义排除了刚开始尚在原点驻留的时间，避免连续时间的“首次回返”歧义。

**定理 28.1（回返几何律与 Green 函数）。** 对任意整数 $m\ge1$，
$$
 \Pr(N\ge m)=\mathfrak r^{m-1},\qquad
 G_0(0)=\begin{cases}
       1/[a(1-\mathfrak r)],&\mathfrak r<1,\\
       +\infty,&\mathfrak r=1 .
 \end{cases}
 \tag{28.2}
$$
如果 $\mathfrak r=1$，则几乎处处有无穷多次回返；若 $\mathfrak r<1$，则几乎处处仅有有限次访问。

**证明。** 令 $\tau_1=0$，$\tau_{m+1}$ 为离散链在 $\tau_m$ 之后第一次访问原点的步数，若不存在则取 $+\infty$。在 $\tau_m<\infty$ 的事件上，强 Markov 性表明从该点出发再次回到原点的条件概率为 $\mathfrak r$，从而 $\Pr(\tau_{m+1}<\infty)=\mathfrak r\Pr(\tau_m<\infty)$。归纳得到 (28.2) 的尾概率。对递减事件取极限可见 $\Pr(N=\infty)$ 在 $\mathfrak r=1$ 时为一，在 $\mathfrak r<1$ 时为零。利用非负和的 Tonelli 定理，
$$
 \mathbb EN=\sum_{m=1}^\infty\Pr(N\ge m)
            =\begin{cases}
              1/(1-\mathfrak r),&\mathfrak r<1,\\
              +\infty,&\mathfrak r=1.
             \end{cases}
$$
又若 $H_n$ 为第 $n$ 次跳跃后到下一次跳跃前的驻留时间（$H_0$ 对应初始驻留），便有
$$
 \mathbb EV
 =\sum_{n=0}^\infty
   \mathbb E[\mathbf1_{\{Y_n=0\}}H_n]
 =\frac1a\sum_{n=0}^\infty\Pr(Y_n=0)=\frac{\mathbb EN}a .
$$
第一步利用占据时间分解，第二步利用驻留时间独立性，证毕。

这个论证避免将“某个非负随机变量期望无穷”误作“它几乎处处无穷”。真正保证这里的几乎处处复返结论的是强 Markov 性给出的几何律，而占据时间期望负责提供容易计算的判别量。

## 28.2　临界维数

**推论 28.2（简单格点游走的复返判据）。** 上述游走在 $d=1,2$ 时复返，在 $d\ge3$ 时暂留，即返回概率严格小于一。

**证明。** 由 (27.8)，$p_t(0)\sim C_dt^{-d/2}$，其中 $C_d=(4\pi\kappa)^{-d/2}>0$。由于 $0\le p_t(0)\le1$，任意有限时间段的积分有限；无穷时间尾与 $\int_1^\infty t^{-d/2}dt$ 同敛散。该积分当且仅当 $d\le2$ 发散。因此由定理28.1 得结论。

二维并非因为扩散停止才复返。事实上 $p_t(0)$ 仍趋零；只是它按约 $1/t$ 的速度衰减，长时间累计仍然发散。在三维中衰减约为 $t^{-3/2}$，累计便有限。改变统一速率 $\kappa$ 相当于重新缩放时间，并不会改变复返和暂留所属的维数。若每个坐标有不同正速率，同样可利用 (27.10) 及总跳跃速率 $a=2\sum_j\kappa_j$ 得到相同的维数结论。

## 28.3　加入质量后的 Green 函数

当原点 Green 值发散时，可以先给时间积分加入正质量参数 $\mu>0$：
$$
 G_\mu(0)=\int_0^\infty e^{-\mu t}p_t(0)\,dt .
 \tag{28.3}
$$
它也等于在独立的速率 $\mu$ 指数杀死时刻之前的平均原点占据时间，因此对每个 $\mu>0$ 有 $0<G_\mu(0)\le1/\mu$。把 (27.5) 的 $x=0$ 情形代入并用 Tonelli 定理，有精确谱积分
$$
 G_\mu(0)=\frac1{(2\pi)^d}
     \int_{[-\pi,\pi]^d}\frac{d\theta}{\mu+\lambda(\theta)} .
 \tag{28.4}
$$
由单调收敛，$\mu\downarrow0$ 时 $G_\mu(0)\uparrow G_0(0)$，可为无穷。

**定理 28.3（一维精确值与二维临界对数）。** 对统一边速率 $\kappa>0$，
$$
 \begin{aligned}
 d=1:\quad&G_\mu(0)=\frac1{\sqrt{\mu(\mu+4\kappa)}}
                  \sim\frac1{2\sqrt{\kappa\mu}},\\
 d=2:\quad&G_\mu(0)\sim\frac1{4\pi\kappa}\log(1/\mu),\\
 d\ge3:\quad&G_\mu(0)\ \longrightarrow G_0(0)<\infty
 \end{aligned}
 \qquad(\mu\downarrow0).
 \tag{28.5}
$$
这里时间单位固定；若将参数无量纲化，可把对数写成 $\log(\kappa/\mu)$ 而不改变等价主项。

**证明。** 当 $d=1$，利用偶性及半角替换 $v=\tan(\theta/2)$，
$$
 \begin{aligned}
 G_\mu(0)&=\frac1\pi\int_0^\pi
      \frac{d\theta}{\mu+2\kappa(1-\cos\theta)}\\
 &=\frac2\pi\int_0^\infty
      \frac{dv}{\mu+(\mu+4\kappa)v^2}
 =\frac1{\sqrt{\mu(\mu+4\kappa)}}.
 \end{aligned}
$$
这立即给出一维等价关系。

当 $d=2$，令 $C=1/(4\pi\kappa)$。对任意 $\varepsilon\in(0,C)$，可选固定的 $T\ge1$ 使得
$$
 (C-\varepsilon)/t\le p_t(0)\le(C+\varepsilon)/t
 \quad(t\ge T).
$$
有限的积分段 $[0,T]$ 在 $\mu\downarrow0$ 时保持有界。长时间尾由 $(C-\varepsilon)I_\mu$ 与 $(C+\varepsilon)I_\mu$ 夹住，其中
$$
 I_\mu=\int_T^\infty e^{-\mu t}\frac{dt}{t}
      =\int_{\mu T}^\infty e^{-u}\frac{du}{u}.
$$
当 $\mu T<1$，后一个积分在 $[\mu T,1]$ 上与 $\int_{\mu T}^1 du/u=\log(1/(\mu T))$ 的差绝对值不超过 $\int_0^1(1-e^{-u})du/u\le1$，在 $[1,\infty)$ 上为固定有限常数。因此 $I_\mu/\log(1/\mu)\to1$，用夹逼界再令 $\varepsilon\downarrow0$ 便得二维结论。最后，三维及以上的结论由推论28.2 与单调收敛直接得到。

## 28.4　三维趋于有限值仍能留下平方根修正

正如无限半线的边界导纳中可能出现非整数幂，三维格点的有限 Green 值在小质量处也不一定有普通线性展开。

**命题 28.4（三维 Green 差的低质量主项）。** 当 $d=3$，
$$
 G_0(0)-G_\mu(0)\sim
       2\sqrt\pi\,(4\pi\kappa)^{-3/2}\sqrt\mu
       \quad(\mu\downarrow0).
 \tag{28.6}
$$

**证明。** 记 $C=(4\pi\kappa)^{-3/2}$。由 $p_t(0)\sim Ct^{-3/2}$，可取某个 $M$ 使得 $p_t(0)\le Mt^{-3/2}$ 对所有 $t>0$ 成立；小时间利用 $p_t(0)\le1$ 即可。两 Green 值有限，故
$$
 \frac{G_0(0)-G_\mu(0)}{\sqrt\mu}
 =\int_0^\infty(1-e^{-u})\mu^{-3/2}p_{u/\mu}(0)\,du
$$
是在差值积分中令 $u=\mu t$ 得到的。被积函数逐点趋于 $C(1-e^{-u})u^{-3/2}$，并由 $M(1-e^{-u})u^{-3/2}$ 控制。此控制函数在零附近为 $O(u^{-1/2})$，在无穷远为 $O(u^{-3/2})$，可积。支配收敛与分部积分给
$$
 \begin{aligned}
 \lim_{\mu\downarrow0}
 \frac{G_0(0)-G_\mu(0)}{\sqrt\mu}
 &= C\int_0^\infty(1-e^{-u})u^{-3/2}\,du\\
 &=2C\int_0^\infty u^{-1/2}e^{-u}\,du
 =2C\sqrt\pi .
 \end{aligned}
$$
边界项在零及无穷远都消失，最后的积分由换元 $u=v^2$ 化为高斯积分。于是 (28.6) 成立。

复返临界区中的发散与暂留区中的非解析修正都来自慢衰减的长时间尾。对于有限图，排除常数零模以后剩余非零谱有正的最小值，其积分可以在质量零附近作更普通的解析展开；无限整格的低频恰恰没有这样的谱间隙。

## 28.5　习题

<div data-mb-exercise="ch28-ex01">

**28.1** 一个从原点出发的连续时间游走，其嵌入链返回概率为 $3/4$，每次驻留独立且均值为 $1/6$。求 $\Pr(N\ge4)$、$\mathbb EN$ 及平均原点总占据时间。

</div>

<div data-mb-exercise="ch28-ex02">

**28.2** 若整格游走的统一边速率从 $\kappa$ 改为 $b\kappa$（$b>0$），证明原点 Green 质量值满足 $G^{(b\kappa)}_\mu(0)=b^{-1}G^{(\kappa)}_{\mu/b}(0)$，并说明回返概率是否变化。

</div>

<div data-mb-exercise="ch28-ex03">

**28.3** 在一维取 $\kappa=1,\mu=2$，计算 $G_\mu(0)$，并由精确式分别给出 $\mu\downarrow0$ 与 $\mu\to\infty$ 时的等价主项。

</div>

<div data-mb-exercise="ch28-ex04">

**28.4** 二维统一速率为 $\kappa=2$，估计截至时间 $T$ 的平均原点累计占据时间 $\int_0^T p_t(0)\,dt$ 在 $T\to\infty$ 时的等价主项。与有质量参数的对数式比较。

</div>

<div data-mb-exercise="ch28-ex05">

**28.5** 三维统一速率为 $\kappa=1$ 时，求 (28.6) 的系数，并解释为何此时 Green 值虽有限，对质量的右导数在零处仍不可能为有限数。

</div>

[查看习题解答](SOLUTIONS.md#第二十八章)
