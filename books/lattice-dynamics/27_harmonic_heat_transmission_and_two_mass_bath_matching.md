# 第二十七章　把热流分到各个频率上，为什么把链条夹得更紧不一定传热更多

接在两端的热浴送来许多频率的随机动量脉冲。并不是每个频率都同样穿得过弹簧链，也不是把摩擦和噪声一起加大就能单调增加净热流。今天只做谐振链里可以完全核查的计算：先把热流写成两端频率响应的积分，再证明每个频率的传输量有一个统一上界，最后对两颗质点独立解出热流，并找到最佳的浴摩擦率。

## 1　由平稳卷积读出动量的频率账

沿用[第二十六章](26_boundary_langevin_chain_stationary_gaussian_heat_current.md)的单位质量链、$K,\Gamma,W,D_T$。定义实频率 $\omega$ 下的位移响应矩阵
$$
 G(\omega)=(K-\omega^2 I+i\omega\Gamma)^{-1}.
$$
它在实频率上总可逆，否则 $(q,i\omega q)$ 会是确定性漂移的虚轴模态。对 Fourier 变换采用核 $e^{-i\omega t}$，一个加到动量方程中的力在频域产生位移 $G$、动量 $i\omega G$。例如可以对因果冲激响应方程 $\ddot q+\Gamma\dot q+Kq=f$ 做 Fourier 变换来核对；响应在时间上指数衰减。

**命题 27.1（热流是传输率的频率积分）。** 令
$$
 \mathcal T(\omega)=4\gamma_L\gamma_R\,\omega^2|G_{1n}(\omega)|^2 .
$$
则稳态由左向右的平均热流为
$$
 J=(T_L-T_R)\int_0^\infty \mathcal T(\omega)\,\frac{d\omega}{2\pi}. \tag{27.1}
$$

**证明。** 在稳态下，动量是过去热浴噪声与因果响应的卷积。用 Itô 等距，将 $\mathbb E p_1^2$ 写成各路冲激响应的平方积分；再对响应使用 Plancherel，由实系数的正负频率共轭性得
$$
 \mathbb E p_1^2
  =\frac2\pi\int_0^\infty \omega^2
      [\gamma_L T_L|G_{11}|^2+\gamma_R T_R|G_{1n}|^2]\,d\omega .
$$
每路热浴噪声强度是 $2\gamma_sT_s$，两路互相独立，所以没有交叉项。取等温 $T_L=T_R=1$，由命题 26.1，左式等于一。将这个归一式乘 $T_L$，再减去上式，留下只有右浴响应的 $\tfrac2\pi\gamma_R(T_L-T_R)\int_0^\infty\omega^2|G_{1n}|^2$。最后乘 $\gamma_L$ 即为 (26.4) 的 $J$，得到 (27.1)。高频 $G=O(\omega^{-2})$，低频在正定 $K$ 下也没有发散，所有积分均有限。$\square$

由于三对角矩阵的端到端逆元分子是 $\prod_{j=1}^{n-1}\kappa_j$，见习题 27.5，连通链的 $G_{1n}$ 非零。所以温差非零时，(27.1) 的热流符号与 $T_L-T_R$ 相同，且不是零。这里的公式并没有假定链内部处处可赋予局部平衡温度。

## 2　两端通道的代数恒等式约束每个频率

**命题 27.2（传输率的单频上界）。** 对每个实 $\omega$，$0\le\mathcal T(\omega)\le1$。

**证明。** 由 $\Gamma=WW^\top$ 及逆矩阵差公式，
$$
 G-G^*=-2i\omega G\Gamma G^* .
$$
令 $H=W^\top G W$，则 $H-H^*=-2i\omega H H^*$。因此两通道矩阵 $S=I_2-2i\omega H$ 满足
$$
 SS^*=I_2-2i\omega(H-H^*)+4\omega^2 H H^*=I_2.
$$
取第一行的平方范数，得 $|S_{12}|^2=1-|S_{11}|^2\le1$；而 $|S_{12}|^2=\mathcal T(\omega)$，所以结论成立。$\square$

这个上界是频率逐点的，不能把它直接在整条正频率轴上积分来给一个有限总上界；积分的高频收敛来自实际响应衰减。较一般的谐振晶格频域热传输可参见[原研究论文](https://arxiv.org/abs/cond-mat/0606465)。

## 3　两颗质点：两浴都加大，净热流先增再减

取
$$
 K=\begin{pmatrix}a&-\kappa\\-\kappa&a\end{pmatrix},
 \qquad a>\kappa>0,\qquad \gamma_L=\gamma_R=\gamma>0 .
$$
令 $q_\pm=(q_1\pm q_2)/\sqrt2$、$p_\pm=(p_1\pm p_2)/\sqrt2$，刚度分别变成 $a-\kappa,a+\kappa$，阻尼仍为 $\gamma$。记 $\bar T=(T_L+T_R)/2$、$\Delta=T_L-T_R$。两个模态的各自噪声方差率均为 $2\gamma\bar T$，但它们的噪声交叉变差率为 $\gamma\Delta$。所以每个模态各自有 $\mathbb E p_\pm^2=\bar T$，温差的信息却没有消失，而在两个模态之间的相关里。

**定理 27.3（双质点精确热流与最优端浴）。** 上述模型有
$$
 J=\frac{\gamma\kappa^2}{2(\kappa^2+\gamma^2 a)}\,\Delta . \tag{27.2}
$$
当 $\Delta\ne0$，最大化 $|J|$ 的唯一摩擦率为 $\gamma=\kappa/\sqrt a$，最大值为 $\kappa|\Delta|/(4\sqrt a)$。

**证明。** 设
$$
 Q_0=\mathbb E(q_+q_-),\quad R=\mathbb E(q_+p_-),\quad
 S_0=\mathbb E(p_+q_-),\quad P=\mathbb E(p_+p_-).
$$
在稳态依次微分这四个矩：
$$
 \begin{aligned}
 R+S_0&=0,\\
 P-(a+\kappa)Q_0-\gamma R&=0,\\
 P-(a-\kappa)Q_0-\gamma S_0&=0,\\
 -(a-\kappa)R-(a+\kappa)S_0-2\gamma P+\gamma\Delta&=0 .
 \end{aligned}
$$
前面三式给 $R=-\kappa Q_0/\gamma$、$P=aQ_0$；第四式给 $Q_0=\gamma^2\Delta/[2(\kappa^2+\gamma^2a)]$。故 $\mathbb E p_1^2=\bar T+P$，代入 $J=\gamma(T_L-\mathbb E p_1^2)$ 得 (27.2)。最后对正 $\gamma$ 求导，$\gamma/(\kappa^2+a\gamma^2)$ 的导数与 $\kappa^2-a\gamma^2$ 同号，因此在唯一临界点达到最大；代入得所写最大值。$\square$

弱摩擦时热浴交换太慢，$J\sim\gamma\Delta/2$；强摩擦时传输也下降，$J\sim\kappa^2\Delta/(2a\gamma)$（均取 $\Delta\ne0$）。两个端点都弱，不等于两个端点都测出低的动量方差。热流在这一模型中由噪声如何耦合到完整的机械运动决定，不由任一点的温度单独决定。

## 习题

<div data-mb-exercise="ch27-ex01">

**27.1　为什么热流频域式里不是两项相加。** 从等温 $\mathbb E p_1^2=1$ 的归一式出发，再推出 (27.1)；指出两路噪声的平方贡献先相加，最后哪里取了温差。

</div>

<div data-mb-exercise="ch27-ex02">

**27.2　验证两浴通道矩阵的幺正性。** 直接从 $G^{-1}-(G^*)^{-1}$ 推导 $G-G^*$。以 $H=W^\top G W$ 证明 $S$ 幺正，并指出哪个矩阵元给出左右传输量。

</div>

<div data-mb-exercise="ch27-ex03">

**27.3　为何两个正规模的边际相同，交叉噪声却不为零。** 写出双质点的正负模噪声增量，计算二者自变差率与交叉变差率，再验证 $p_\pm$ 的方差。

</div>

<div data-mb-exercise="ch27-ex04">

**27.4　把强、弱浴两个极限和最佳值放在一起。** 从 (27.2) 求 $\gamma\downarrow0$ 与 $\gamma\to\infty$ 时的热流首项。用算术几何平均不等式重得最佳 $\gamma$，并说明 $\Delta=0$ 时为何没有唯一最佳值。

</div>

<div data-mb-exercise="ch27-ex05">

**27.5　端到端逆元的分子不会漏掉某条弹簧。** 对定义 $G$ 的三对角矩阵，按余子式直接证明 $G_{1n}=\prod_{j=1}^{n-1}\kappa_j/\det(G^{-1})$。用它说明为什么连通链的正频率传输不会恰为零。

</div>

[查看习题解答](SOLUTIONS.md#第二十七章)
