# 第三十三章　基态之间若只差极微小的能量，大量玻色粒子会不会放大这个差别

上一章中几个基态完全简并，所以正则平衡在这些模式间无偏地分配大量粒子，其占据比例有均匀单纯形极限。但若每个粒子的能量差虽小，总粒子数 $N$ 却很大，这些差值的累积可能仍然产生可见的 Gibbs 权重。本章在固定模式数的数学极限里，研究低能级间能差恰为 $N^{-1}$ 量级时的单纯形倾斜，并在两个模式的精确几何和中区分更小、更大以及固定正能隙的不同极限。它解释为何先取能隙零与先取大粒子数并不能随意交换。

## 33.1　近简并的正则占据模型

设 $g\ge2$ 个低能模式随总数 $N$ 具有能量 $E_{i,N}=\lambda_i/(\beta N)$（$i=1,\ldots,g$），其中固定 $\beta>0$、$\lambda_i\ge0$ 且至少一个为零。其他 $r$ 个激发模式具有固定正能量 $\varepsilon_j>0$，仍记 $q_j=e^{-\beta\varepsilon_j}\in(0,1)$。对足够大 $N$，所有低能模式比任何激发模式低。共同能量平移不改变正则律，所以只考虑这样的非负相对能量而不丧失目标模型的相对偏差。

占据权为
$$
 \exp\!\left(-\sum_{i=1}^g \lambda_i K_i/N\right)
   \prod_{j=1}^r q_j^{M_j},
 \quad \sum_i K_i+\sum_jM_j=N .
 \tag{33.1}
$$
这里把单粒子能隙乘总粒子数后得到无量纲的 $\lambda_i$。如果能差固定正值而不是随 $N$ 缩小，低能占据的极限将不同；末节将对此说明。

沿用上一章 $D_n=\binom{n+g-1}{g-1}$（负 $n$ 时为零）。定义
$$
 B_N(n)=
 \sum_{\boldsymbol k:\,\sum k_i=n}
              e^{-\sum_i\lambda_i k_i/N}\quad(0\le n\le N),
 \qquad B_N(n)=0\ (n<0).
 \tag{33.2}
$$
显然 $e^{-\lambda_{\max}}D_n\le B_N(n)\le D_n$ 对 $0\le n\le N$ 成立。正则配分函数为
$Z_N^{(\lambda)}=\sum_{\boldsymbol m}B_N(N-|\boldsymbol m|)\prod_jq_j^{m_j}$。
令 $\nu_g$ 表示上一章均匀单纯形分布，定义正数
$$
 Z_\lambda=\int \exp(-\lambda\cdot p)\,d\nu_g(p),\qquad
 d\nu_\lambda(p)=Z_\lambda^{-1}e^{-\lambda\cdot p}\,d\nu_g(p).
 \tag{33.3}
$$
它是所需的倾斜单纯形概率律，不是由独立比例随机变量相乘得到的密度。

## 33.2　倾斜律的严格大粒子数极限

**定理 33.1（近简并的 Gibbs 单纯形极限）。** 令 $Q$、$C$、$\boldsymbol G$ 与定理32.1 相同。对 (33.1) 的正则律有
$$
 \frac{Z_N^{(\lambda)}}{CD_N}\longrightarrow Z_\lambda,\qquad
 \|\mathcal L_N(\boldsymbol M)-Q\|_{\rm TV}\longrightarrow0,\qquad
 \left(\boldsymbol K/N,\boldsymbol M\right)
       \Longrightarrow(P_\lambda,\boldsymbol G),
 \tag{33.4}
$$
其中 $P_\lambda\sim\nu_\lambda$ 且与 $\boldsymbol G$ 独立。

**证明。** 固定 $s=|\boldsymbol m|$。$B_N(N-s)/D_{N-s}$ 是均匀分割 $N-s$ 个粒子时的 $\exp(-\lambda\cdot\boldsymbol K/N)$ 期望，由定理32.4 证明中的均匀分割比例收敛及 $(N-s)/N\to1$，其极限为 $Z_\lambda$。另一方面 $D_{N-s}/D_N\to1$，所以 $B_N(N-s)/D_N\to Z_\lambda$。这个比值在全部 $s$ 上被一控制。用 $Q$ 表达配分函数
$$
 Z_N^{(\lambda)}
      =CD_N\,\mathbb E_Q[B_N(N-S)/D_N],
 \quad S=\sum_jG_j .
$$
支配收敛得到首式；激发占据边际对于 $Q$ 的密度是上述比值除以其 $Q$ 期望，故逐点趋一且充分大 $N$ 被统一常数控制，得到全变差收敛。

固定激发占据 $\boldsymbol m$ 下，基态法由均匀分割乘权 $e^{-\lambda\cdot\boldsymbol k/N}$ 再归一化。对任意有界连续的比例测试函数，其加权期望由均匀分割极限收敛到 $\nu_\lambda$ 的期望（分母极限 $Z_\lambda>0$）。最后同定理32.4 在有限多个 $\boldsymbol m$ 上取极限、用激发占据全变差收敛控制尾部，即得到联合独立极限。证毕。

注意这一结论虽然称为近简并，却不要求各 $\lambda_i$ 相等。它们在 $N\to\infty$ 时保持有限，决定了非平凡的低能模式选择偏好。若共同加上常数 $\lambda_i\mapsto\lambda_i+c$，$\nu_\lambda$ 不变，但低能配分首系数 $Z_\lambda$ 会乘 $e^{-c}$；这是概率归一化与配分函数整体因子的区别。

## 33.3　倾斜参数的均值与协方差

将 $Z_\lambda$ 看作任意实向量 $\lambda$ 的函数（紧单纯形上指数有界，仍能定义），定义 $\Phi(\lambda)=\log Z_\lambda$。

**命题 33.2（基态极限比例的响应）。** 有
$$
 \partial_{\lambda_i}\Phi=-\mathbb E_{\nu_\lambda}P_i,\qquad
 \partial_{\lambda_i}\partial_{\lambda_j}\Phi
     =\operatorname{Cov}_{\nu_\lambda}(P_i,P_j).
 \tag{33.5}
$$
该 Hessian 为半正定，在共同位移方向 $(1,\ldots,1)$ 上为零，且在其正交补上严格正定。

**证明。** 在每个参数紧集上，单纯形紧且 $0\le p_i\le1$，故可逐项对 $Z_\lambda$ 的积分求导。一次对数导数给第一式，二次对数导数由归一化权重求导得到协方差。对任意 $a\in\mathbb R^g$，其 Hessian 二次型是 $\operatorname{Var}(a\cdot P)$，因此非负。共同位移方向给 $a\cdot P$ 常数，二次型零。若 $a$ 不全相等，线性函数 $a\cdot p$ 在单纯形上非恒定，而 $\nu_\lambda$ 在相对内部有严格正密度，故其方差严格为正。证毕。

因此提高某个模式的相对能量（增大 $\lambda_i$）会严格降低它本身的极限平均比例，因为 $\partial_{\lambda_i}\mathbb E P_i=-\operatorname{Var} P_i<0$。其他模式的具体变化由协方差决定，而共同位移不造成任何概率偏好。

## 33.4　两个模式的精确有限和及三个能隙尺度

**例题 33.3（近简并的两态极限）。** 取 $g=2$、$\lambda_1=0,\lambda_2=c\ge0$，写 $p=P_2$。$\nu_2$ 在 $[0,1]$ 上均匀，所以
$$
 Z_\lambda=\int_0^1 e^{-cp}\,dp=\frac{1-e^{-c}}c
$$
（$c=0$ 按连续极限取一），$p$ 的密度为 $ce^{-cp}/(1-e^{-c})$（$c>0$）。由 (33.5)，
$$
 \mathbb E p=\frac1c-\frac1{e^c-1},\qquad
 \operatorname{Var}(p)=\frac1{c^2}-\frac{e^c}{(e^c-1)^2}.
 \tag{33.6}
$$
当 $c\downarrow0$，均值趋 $1/2$、方差趋 $1/12$（可由有界密度的支配收敛直接得出）。当 $c\to\infty$，均值和方差分别约为 $c^{-1}$、$c^{-2}$，低能量模式占据优越性越来越强。

进一步取只有两个模式、无其他激发模式，能量分别为零和 $\Delta_N>0$，令 $t_N=\beta\Delta_N$。较高能模式的占据数 $K$ 有精确分布
$$
 \mathbb P_N(K=k)=\frac{e^{-t_Nk}}{\sum_{j=0}^N e^{-t_Nj}}
          =\frac{(1-e^{-t_N})e^{-t_N k}}{1-e^{-(N+1)t_N}},
 \quad 0\le k\le N .
 \tag{33.7}
$$
这就是参数为 $1-e^{-t_N}$ 的几何分布条件于 $K\le N$ 的法。

**定理 33.4（两个低能模式的尺度区分）。**

一、若 $Nt_N\to c\in[0,\infty)$，则 $K/N$ 弱收敛到例题33.3 的 $p$ 分布（$c=0$ 时均匀）。

二、若 $t_N\downarrow0$ 且 $Nt_N\to\infty$（其实仅需 $t_N\to0$），则 $t_NK\Longrightarrow \operatorname{Exp}(1)$，而 $K/N\to0$ 依概率。

三、若 $t_N\to t>0$，则 $K$ 弱收敛到概率质量 $(1-e^{-t})e^{-tk}$（$k\ge0$）的几何分布，$K/N\to0$ 依概率。

**证明。** 第一种情形，将 (33.7) 写为权重 $e^{-(Nt_N)k/N}$。在 $x\in[0,1]$ 上该权函数一致趋于 $e^{-cx}$，用 Riemann 和对连续测试函数求期望，分子分母分别收敛相应积分，得到所述倾斜分布。

第二种情形，令 $\tilde K_N$ 是未截断的几何变量，则 $\mathbb P(\tilde K_N>N)=e^{-(N+1)t_N}\to0$，条件截断的全变差误差就是该尾概率（与上一章 $g=1$ 的证明同理）。对 $x\ge0$，$\mathbb P(t_N\tilde K_N>x)=e^{-t_N(\lfloor x/t_N\rfloor+1)}\to e^{-x}$，给指数极限；乘以 $1/(Nt_N)\to0$ 得 $K/N\to0$ 依概率。第三种情形，未截断几何法的各点概率趋于参数 $1-e^{-t}$ 的相应概率，尾部由统一正能隙指数控制；截断误差仍趋零，故弱收敛及紧性给比值趋零。证毕。

所以“几乎简并”必须说明能隙与粒子总数怎样一起变化。先置能隙为零得到均匀分割；固定一个极小但正的能隙然后让 $N$ 趋无穷，则绝大多数粒子选择最低能级。这不是矛盾，而是不同的参数极限。

## 习题

<div data-mb-exercise="ch33-ex01">

**练习 33.1。** 在 (33.3) 的倾斜单纯形律中，将所有 $\lambda_i$ 加同一个实常数，直接验证概率分布不变，并求归一化常数的变化。

</div>

<div data-mb-exercise="ch33-ex02">

**练习 33.2。** 对 $g=2,\lambda_1=0,\lambda_2=c>0$，使用 $Z_\lambda=(1-e^{-c})/c$ 对数微分，求 (33.6) 中两个公式。

</div>

<div data-mb-exercise="ch33-ex03">

**练习 33.3。** 若所有 $\lambda_i=0$，说明定理33.1 的极限恰退回定理32.4；并由 (33.5) 求此时 Hessian 的对角元与非对角元。

</div>

<div data-mb-exercise="ch33-ex04">

**练习 33.4。** 两模式模型中 $t_N=N^{-2}$、$t_N=2/N$、$t_N=N^{-1/2}$、$t_N=1$，分别指出定理33.4 适用哪一种情形、较高能模式的合适占据尺度及极限法。

</div>

<div data-mb-exercise="ch33-ex05">

**练习 33.5。** 对 (33.7) 的截断几何法，证明可与未截断几何法以失败概率恰 $e^{-(N+1)t_N}$ 的方式作耦合：先抽未截断变量，若超出 $N$ 就重新按条件截断法抽样。说明这一证据为何足以保证在第二种能隙尺度中二者的缩放极限相同。

</div>
