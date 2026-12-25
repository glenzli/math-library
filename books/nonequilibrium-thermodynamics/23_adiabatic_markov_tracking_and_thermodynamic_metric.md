# 第二十三章　缓慢移动平衡，滞后的第一项怎样求

[第二十二章](22_moving_equilibrium_entropy_tracking_and_lag_bounds.md)的二态模型里，慢驱动产生与移动速度成正比的偏差。但用一个松弛率描述任意网络并不够：同一参考分布向两个不同方向移动，所需的跃迁可能相差很大。对有限可逆链，可以直接解一个零总质量的线性方程，得到滞后的方向、大小和一个周期的首项熵产。

## 23.1　慢时间上的修正方程

取有限状态集 $E$，至少有两个状态。时间参数 $s\in[0,1]$；物理时间 $t=s/\varepsilon$，其中 $\varepsilon>0$ 为速率比例。沿用概率行向量约定，实际概率 $p(s)$ 满足
$$
                  \varepsilon p'(s)=p(s)L_s .
 \tag{23.1}
$$
假定 $L_s$ 为 $C^1$ 生成元矩阵，严格正的概率行向量 $\pi_s$ 为 $C^2$，每个 $L_s$ 关于 $\pi_s$ 可逆，且有统一 Poincaré 界：
$$
   \mathcal E_s(v,v)\ge\gamma\sum_x\pi_s(x)v(x)^2,\qquad
   \sum_x\pi_s(x)v(x)=0,\qquad \gamma>0 .
 \tag{23.2}
$$
这里
$\mathcal E_s(v,w)=\tfrac12\sum_{x,y}\pi_s(x)q_s(x,y)(v(x)-v(y))(w(x)-w(y))$，
$L_s$ 乘列向量函数时给出后向算子。由详细平衡，
$(zL_s)(x)=\pi_s(x)L_s(z/\pi_s)(x)$ 对任意行向量 $z$ 成立。

在 $p\approx\pi_s+\varepsilon u_s$ 的代入式中，零阶因 $\pi_sL_s=0$ 消去，第一阶给
$$
                u_sL_s=\pi_s',\qquad \sum_xu_s(x)=0.
 \tag{23.3}
$$
这是一个良定义的方程。在零总质量空间，$z\mapsto zL_s$ 保持该空间；若 $zL_s=0$，取 $v=z/\pi_s$，得 $\mathcal E_s(v,v)=0$，故 (23.2) 令 $z=0$。有限维单射随即给出满射。$\sum_x\pi_s'(x)=0$，所以 (23.3) 有唯一解，且因原矩阵场为 $C^1$、右端为 $C^1$，其解关于 $s$ 为 $C^1$；例如可在零总质量空间的固定基下用伴随矩阵除以非零行列式求解。定义
$$
                 \|z\|_s^2=\sum_x z(x)^2/\pi_s(x),\qquad
                 B=\max_{s,x}\bigl|(\log\pi_s(x))'\bigr|.
$$

**定理 23.1（含初层的定量展开）。** 当 $\varepsilon B\le\gamma$ 时，误差
$e(s)=p(s)-\pi_s-\varepsilon u_s$ 满足
$$
    \|e(s)\|_s\le e^{-\gamma(s-s_0)/(2\varepsilon)}
                                \|e(s_0)\|_{s_0}
        +\frac{2\varepsilon^2}{\gamma}
             \max_{v\in[0,1]}\|u_v'\|_v\,
               [1-e^{-\gamma(s-s_0)/(2\varepsilon)}]
      \quad (0\le s_0\le s\le1).
 \tag{23.4}
$$

**证明。** 对齐次方程 $\varepsilon z'=zL_s$，零总质量保持。对范数平方求导并用详细平衡：
$$
 \frac12(\|z\|_s^2)'=
   -\frac1{\varepsilon}\mathcal E_s(z/\pi_s,z/\pi_s)
   -\frac12\sum_x (\log\pi_s(x))'\,\frac{z(x)^2}{\pi_s(x)}
   \le-\frac{\gamma}{2\varepsilon}\|z\|_s^2.
$$
因此从 $s_0$ 到 $s$ 的齐次传播在该范数下收缩至多
$e^{-\gamma(s-s_0)/(2\varepsilon)}$。由 (23.3)，$\varepsilon e'=eL_s-\varepsilon^2u_s'$。使用变常数公式，把强迫 $-\varepsilon u_s'$ 各时刻的贡献以齐次收缩率积分，即得 (23.4)。$\square$

若取初态 $p(0)=\pi_0$，零阶近似初始正确，却一般有 $e(0)=-\varepsilon u_0$。这项随慢时间指数消失，并不否定把 $\varepsilon u_s$ 作为初层之后的一阶项。

## 23.2　周期驱动中的熵与准静态度量

若 $L_s,\pi_s$ 以周期一延拓为同样光滑的函数，则 (23.3) 中的 $u_s$ 也周期。对足够小的 $\varepsilon$，存在唯一同周期概率解。事实上，有限连续生成元的演化保正、保总质量：加上统一常数倍的恒等矩阵使各时刻的矩阵逐项非负，对加移后的方程迭代积分得到非负演化，再乘正标量消去所加常数；总质量由 $L_s\mathbf 1=0$ 保持。一个周期的演化便把概率单纯形映到自己，并因 $\pi_0=\pi_1$ 在 $\|\cdot\|_0$ 距离下严格收缩。因此其不动概率存在且唯一。将周期性 $\|e(1)\|_{s=1}=\|e(0)\|_{s=0}$ 代入 (23.4)，移去严格小于一的共同因子，便得 $\|e(0)\|_0\le 2\varepsilon^2\max\|u'\|/\gamma$；同界对整个周期也成立。

写 $r_s=u_s/\pi_s$，对周期解的密度 $f_s=p(s)/\pi_s$ 有 $f_s=1+\varepsilon r_s+O(\varepsilon^2)$，逐坐标、在整个周期上一致，因为有限态且所有 $\pi_s(x)$ 有共同正下界。以 Boltzmann 常数置一的无量纲相对熵及物理时间的跃迁熵产率分别为
$$
 \begin{aligned}
   H(p\mid\pi_s)&=\tfrac{\varepsilon^2}{2}\sum_x\pi_s(x) r_s(x)^2
                       +O(\varepsilon^3),\\
   \sigma(s)&=\mathcal E_s(f_s,\log f_s)
             =\varepsilon^2\mathcal E_s(r_s,r_s)+O(\varepsilon^3).
 \end{aligned}
 \tag{23.5}
$$
第一式用 $(1+h)\log(1+h)=h+h^2/2+O(h^3)$ 并消去 $\sum_x\pi_s(x)(f_s(x)-1)=0$；第二式将每条边上的密度之差和对数密度之差分别展开到一阶，两个一阶项相乘。一次物理周期长度为 $1/\varepsilon$，所以总跃迁熵产是
$$
      \int_0^{1/\varepsilon}\sigma(\varepsilon t)\,dt
         =\varepsilon\int_0^1\mathcal E_s(r_s,r_s)\,ds+O(\varepsilon^2).
 \tag{23.6}
$$

在给定 $s$，把零均值函数空间上的正定算子记为 $D_s=-L_s$。由 (23.3)，$r_s=-D_s^{-1}(\pi_s'/\pi_s)$。对零总质量切向量 $v,w$，定义
$$
       g_s(v,w)=\langle v/\pi_s,D_s^{-1}(w/\pi_s)\rangle_{\pi_s}.
 \tag{23.7}
$$
$g_s$ 是对称正定双线性型：$D_s$ 在这个空间上自伴正定，故其逆也如此。特别地 $\mathcal E_s(r_s,r_s)=g_s(\pi_s',\pi_s')$。同一瞬时平衡和同一切向量下，改变跃迁网络仍可能改变 $D_s^{-1}$；这不是只由分布本身规定的距离。

**算例：两状态、可变松弛率。** 令 $\pi_s=(1-r(s),r(s))$，$q_s(0,1)=\lambda(s)r(s)$、$q_s(1,0)=\lambda(s)(1-r(s))$，其中 $\lambda(s)>0$ 且具备上述正则性。零总质量空间上行乘 $L_s$ 恰等于乘 $-\lambda(s)$，所以 $u_s=-\pi_s'/\lambda(s)$。沿这条参考曲线，
$$
                g_s(\pi_s',\pi_s')
                    =\frac{[r'(s)]^2}{\lambda(s)r(s)(1-r(s))}.
$$
分母里的 $\lambda$ 来自松弛；另一因子 $r(1-r)$ 是该态指标的瞬时方差。即便距离两端都不变，将所有速率同时翻倍也会让领先的总跃迁熵产减半。在[下一章](24_periodic_markov_currents_and_no_pumping.md)中，同一阶滞后将决定一个可能不随 $\varepsilon$ 消失的周期净流。

## 23.3 习题

<div data-mb-exercise="ch23-ex01">

**23.1　初态恰好平衡时的一阶误差。** 取 $p(0)=\pi_0$，由 (23.4) 找一个趋于零的慢时间 $s_\varepsilon$，使得从该时刻起原来 $O(\varepsilon)$ 的初层贡献至多 $O(\varepsilon^2)$。

</div>

<div data-mb-exercise="ch23-ex02">

**23.2　直接解二态滞后。** 在二态例中取常 $\lambda>0$，记实际占据第二态的概率为 $P(s)$。若 $P(0)=r(0)-\varepsilon r'(0)/\lambda$ 且 $\varepsilon$ 足够小，直接用标量方程证明 $\sup_s|P-r+\varepsilon r'/\lambda|\le\varepsilon^2\|r''\|_\infty/\lambda^2$。

</div>

<div data-mb-exercise="ch23-ex03">

**23.3　重排一段协议的时间。** 记单位参数路径的速度长度为 $\ell(s)=\sqrt{g_s(\pi_s',\pi_s')}$，假定它连续且处处正。对于保持同一条 $(L,\pi)$ 轨迹、只改时间参数的单调 $C^1$ 重参数，证明 (23.6) 的领先积分至少是 $(\int_0^1\ell(s)\,ds)^2$，并给出使度量速度为常数的参数选择。若要求重参数后的协议具备正文的光滑性，可进一步假定 $\ell$ 为 $C^1$。

</div>

<div data-mb-exercise="ch23-ex04">

**23.4　放松一倍会怎样。** 若把每个 $L_s$ 改成 $c(s)L_s$，且 $c(s)>0$ 为 $C^1$ 函数，求 (23.3) 的新解与 (23.7) 的新度量。框定这个说法是在路径不变、物理跃迁速率改变的意义下。

</div>

<div data-mb-exercise="ch23-ex05">

**23.5　给参考分布一个正弦摆动。** 在二态例中取 $\lambda(s)=\lambda$ 为常数，$r(s)=1/2+b\sin(2\pi s)$，$|b|<1/2$。计算 $b\to0$ 时 (23.6) 领先积分的二次项，并说明这是先取慢驱动再考察小摆幅的展开。

</div>

[查看习题解答](SOLUTIONS.md#第二十三章)
