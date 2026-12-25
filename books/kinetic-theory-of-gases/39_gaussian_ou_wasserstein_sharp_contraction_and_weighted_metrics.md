# 第三十九章　线性速度松弛在二阶运输距离下收缩多快，为什么换一种加权距离可能更合适

第三十五章证明保持标准 Gaussian 的线性 OU 通道具有依赖最大奇异值的精确熵收缩系数。现在使用上一章的二阶运输距离，不再要求输入概率密度存在，也不要求两个输入都是 Gaussian。共同噪声的耦合给这一距离的精确最坏收缩量；对非对称但稳定的漂移，还能选出由 Lyapunov 方程获得的加权度量，使局部欧氏距离的短时膨胀在加权度量中转化为严格指数收缩。

## 39.1　共同噪声给线性通道的锐运输系数

对实矩阵 $C\in\mathbb R^{d\times d}$ 及一个独立的固定噪声概率 $Z$（具有有限二阶矩）定义通道
$$
 K\mu=\operatorname{Law}(CX+Z),\quad X\sim\mu,\quad Z\perp X.
 \tag{39.1}
$$
这是抽象线性随机作用，噪声未必是 Gaussian。

**定理 39.1（精确 Lipschitz 常数）。** 对任意 $\mu,\nu\in\mathcal P_2(\mathbb R^d)$，
$$
 W_2(K\mu,K\nu)\le\|C\|_{\rm op}W_2(\mu,\nu).
 \tag{39.2}
$$
该统一常数精确，甚至限制两输入为同一固定正定协方差的 Gaussian 平移族，仍无法减小这个系数。

**证明。** 取任一耦合 $(X,Y)$，再抽取同一个与二者独立的 $Z$。输出边际分别为 $K\mu,K\nu$，输出差恰 $C(X-Y)$，因此
$$
 W_2(K\mu,K\nu)^2\le\mathbb E|C(X-Y)|^2
                         \le\|C\|_{\rm op}^2\mathbb E|X-Y|^2 .
$$
对全部输入耦合取下确界。为见尖锐性，令 $\nu$ 为 $\mu$ 的平移 $h$。平移耦合给 $W_2(\mu,\nu)\le |h|$；任意耦合的差均值是 $h$，由 Jensen 不等式代价不小于 $|h|^2$，故恰等。输出仍互为平移 $Ch$，距离为 $|Ch|$。取非零 $h$ 指向 $C$ 的最大右奇异向量，达到常数。初始 $\mu$ 可任取固定正定协方差的 Gaussian。证毕。

注意最坏系数只依赖 $C$，与噪声强弱无关；这不是说噪声对单个分布的形态无影响，而是刚性平移的差完全不会被共同平移噪声额外抹掉。在有对称漂移时本征值可能直接编码收缩方向，非对称漂移时真正决定有限时间的仍是奇异值。

## 39.2　白化 OU 转移及保持不变分布时的精确倍率

取线性 OU 方程
$$
 dV_t=-BV_tdt+Q^{1/2}dW_t
 \tag{39.3}
$$
其中 $B$ 为实矩阵、$Q\ge0$ 对称半正定，且初态独立于未来 Brownian 运动。线性解给
$$
 V_t=C_tV_0+Z_t,\qquad C_t=e^{-tB},\quad
 \operatorname{Cov}Z_t=Q_t=\int_0^t C_sQC_s^{\mathsf T}ds.
 \tag{39.4}
$$
其中 $Z_t$ 为与初态独立的中心 Gaussian。在第三十五章取 $Q=B+B^{\mathsf T}\ge0$、单位 Gaussian 不变时，$Q_t=I-C_tC_t^{\mathsf T}\ge0$，故 $\|C_t\|_{\rm op}\le1$。由定理39.1，
$$
 \sup_{\mu\ne\nu}\frac{W_2(K_{C_t}\mu,K_{C_t}\nu)}{W_2(\mu,\nu)}
 =\|C_t\|_{\rm op}.
 \tag{39.5}
$$
尤其相对于不变的 $\gamma_d=N(0,I)$，$\sup_{\mu\ne\gamma_d}W_2(K_{C_t}\mu,\gamma_d)/W_2(\mu,\gamma_d)$ 也是同一数值，由不变态的平移达到。第三十五章给的相对熵倍率为这一数值的平方；虽然数学机理不同，两者最坏界限都由同样的平移 Gaussian 族达到。

对一般 OU 若存在正定不变协方差 $\Sigma_\infty$ 满足
$$
 B\Sigma_\infty+\Sigma_\infty B^{\mathsf T}=Q,
 \tag{39.6}
$$
则 $Q_t=\Sigma_\infty-C_t\Sigma_\infty C_t^{\mathsf T}$，因为求导 $C_t\Sigma_\infty C_t^{\mathsf T}$ 即得。将速度坐标变为 $Y=\Sigma_\infty^{-1/2}V$，转移线性部分是
$$
 \widehat C_t=\Sigma_\infty^{-1/2}C_t\Sigma_\infty^{1/2},
 \qquad I-\widehat C_t\widehat C_t^{\mathsf T}\ge0 .
$$
故白化后的标准 Euclid 距离同样具有精确倍率 $\|\widehat C_t\|_{\rm op}\le1$。这是按不变协方差对各方向尺度进行校准所得到的收缩；未白化的速度 Euclid 距离可能暂时扩大。

## 39.3　稳定漂移下的 Lyapunov 加权距离

取任意对称正定矩阵 $P$。对速度差定义范数 $|x|_P^2=x^{\mathsf T}Px$，以此为耦合代价定义
$$
 W_{2,P}(\mu,\nu)=\inf_{(X,Y)}(\mathbb E|X-Y|_P^2)^{1/2}.
$$
这就是将两个分布经 $P^{1/2}$ 作线性变换之后的普通 $W_2$ 距离，故仍是度量。由定理39.1 对坐标变换应用，
$$
 \sup_{\mu\ne\nu}\frac{W_{2,P}(K\mu,K\nu)}{W_{2,P}(\mu,\nu)}
      =\|P^{1/2}CP^{-1/2}\|_{\rm op}.
 \tag{39.7}
$$

**定理 39.2（稳定线性漂移的严格加权收缩）。** 若 $B$ 的全部复本征值实部严格正，则存在唯一对称正定矩阵
$$
 P=\int_0^\infty e^{-sB^{\mathsf T}}e^{-sB}ds
 \tag{39.8}
$$
满足 $B^{\mathsf T}P+PB=I$。对于 (39.3) 的转移和任意固定半正定 $Q$，
$$
 W_{2,P}(K_t\mu,K_t\nu)
       \le e^{-t/(2\lambda_{\max}(P))} W_{2,P}(\mu,\nu).
 \tag{39.9}
$$

**证明。** 由 Jordan 形，每项矩阵指数为至多一个多项式乘负指数；取小于最小实部的固定 $\omega>0$，有 $\|e^{-sB}\|\le M e^{-\omega s}$。故积分收敛，且对非零 $x$，被积二次型 $|e^{-sB}x|^2$ 在零时为正，因连续性积分严格正，所以 $P>0$。求导 $e^{-sB^{\mathsf T}}e^{-sB}$ 并积分得到方程。若 $P_1,P_2$ 均为解，差矩阵 $D$ 满足 $B^{\mathsf T}D+DB=0$，故 $e^{-sB^{\mathsf T}}De^{-sB}$ 恒等于 $D$，又随 $s\to\infty$ 趋零；因此 $D=0$。

令确定性差 $x_t=e^{-tB}x_0$，则
$$
 \frac d{dt}|x_t|_P^2=-x_t^{\mathsf T}
        (B^{\mathsf T}P+PB)x_t=-|x_t|^2
        \le-\lambda_{\max}(P)^{-1}|x_t|_P^2 .
$$
积分给 $|x_t|_P\le e^{-t/(2\lambda_{\max}P)}|x_0|_P$。对任意两个输入使用共同噪声耦合，取下确界即得 (39.9)。证毕。

例如 $B=\begin{pmatrix}1&b\\0&1\end{pmatrix}$、$b>2$，其全部本征值实部都是一，但对初差 $x=(1,-1)/\sqrt2$，$\left.\frac d{dt}|e^{-tB}x|^2\right|_{t=0}=b-2>0$。因此不能断言在 Euclid 距离下每个小时间都收缩：由两个平移初分布就得到短时距离严格扩大。加权矩阵可显式求出
$$
 P=\begin{pmatrix}
 1/2&-b/4\\ -b/4&1/2+b^2/4
 \end{pmatrix},
$$
通过代回 $B^{\mathsf T}P+PB=I$ 核对；它的行列式为 $1/4+b^2/16>0$，故严格正定。该度量消掉了上述短时膨胀，但将估计换回原欧氏距离时，仍须付出范数等价常数 $\sqrt{\lambda_{\max}(P)/\lambda_{\min}(P)}$，不可把加权指数直接当成原距离的单位前因子界。

## 39.4　Gaussian 熵与运输的一个精确不等式

对正定 Gaussian $\mu=N(m,\Sigma)$ 和标准参考态 $\gamma_d$，可直接计算相对熵（将两密度对数相减并取期望）：
$$
 D(\mu\|\gamma_d)=\tfrac12[|m|^2+
                    \operatorname{tr}\Sigma-d-\log\det\Sigma].
$$
令 $\lambda_j>0$ 为 $\Sigma$ 的特征值，则 (38.4) 给
$$
 W_2(\mu,\gamma_d)^2=|m|^2+\sum_j(\sqrt{\lambda_j}-1)^2 .
$$

**推论 39.3（Gaussian 族的熵—运输比较）。** 对上述 Gaussian 态，
$$
 W_2(\mu,\gamma_d)^2\le2D(\mu\|\gamma_d),
 \tag{39.10}
$$
且等号当且仅当 $\Sigma=I$。

**证明。** 两边相减可写为
$$
 2D-W_2^2
  =2\sum_j[\sqrt{\lambda_j}-1-\log\sqrt{\lambda_j}]\ge0,
$$
因为对 $u>0$ 有 $u-1\ge\log u$，等号恰 $u=1$。故仅 $\lambda_j$ 均为一时达到，等价于 $\Sigma=I$。证毕。

因此对 Gaussian 初态，在参考不变 Gaussian 的通道中，熵控制二阶运输距离，且最坏相对系数来自平移而非协方差变化。但 (39.10) 在这里仅用 Gaussian 协方差公式证明；更一般概率态的 Gaussian 运输—熵不等式需要额外论证，不能由协方差公式直接推出。反向也不存在对所有正定 Gaussian 的固定常数界 $D\le cW_2^2$：令某个方差 $\lambda\downarrow0$ 而其余不变，距离平方趋于一，相对熵却因 $-\log\lambda$ 发散。

## 习题

<div data-mb-exercise="ch39-ex01">

**练习 39.1。** 若线性随机通道的 $C=\operatorname{diag}(1/2,3/4)$，求普通二阶运输距离的精确统一倍率，并构造达到它的两个平移分布。

</div>

<div data-mb-exercise="ch39-ex02">

**练习 39.2。** 对一维 OU $dV=-bVdt+\sqrt{2b}\,dW_t$、$b>0$，初态 $N(m,\sigma^2)$，计算时间 $t$ 的均值和协方差，以及距标准 Gaussian 的精确二阶距离平方。

</div>

<div data-mb-exercise="ch39-ex03">

**练习 39.3。** 对 $B=\operatorname{diag}(b_1,b_2)$、$b_i>0$，求 Lyapunov 矩阵 (39.8) 和加权距离收缩的 (39.9) 指数，比较真正的最慢方向。

</div>

<div data-mb-exercise="ch39-ex04">

**练习 39.4。** 对 $B=\begin{pmatrix}1&3\\0&1\end{pmatrix}$，验证 (39.8) 的显式矩阵；取初差 $(1,-1)/\sqrt2$，核对普通距离平方的初始增长率及加权平方距离初始下降率。

</div>

<div data-mb-exercise="ch39-ex05">

**练习 39.5。** 对一维 $N(0,\lambda)$ 与标准 Gaussian 比较 (39.10) 两侧，在 $\lambda=4$ 时计算二者之差；再求 $\lambda\downarrow0$ 的极限行为。

</div>
