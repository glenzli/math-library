# 第九章　把链切开以后，谱隙里的振动能留在端点吗

第八章的无限链在两条频带之间没有传播波。如果只留下右半条链，一个振型可以在左端振得明显，越往右越小。但“往右能衰减”还不够：它还必须满足链实际截断时的力平衡。把缺掉的弹簧接到固定端，和把那根弹簧直接拆掉，得到的结果并不一样。因此我们先查某个衰减解能否通过端点的力平衡，再问有限长度会怎样改变原来的频率。

## 9.1 最左边少的那根弹簧怎么办

保留第 $n=0,1,2,\ldots$ 格，先遇到 $u_0$，故切断的是原来连 $v_{-1}$ 到 $u_0$ 的格间弹簧。可选择在 $u_0$ 接一根劲度为 $\kappa\ge0$ 的弹簧到固定点：$\kappa=k_{\mathrm{out}}$ 称为补偿端，保留原有的对角恢复力；$\kappa=0$ 称为自由端，没有另接弹簧。后者不是把 $v_{-1}$ 的位移设成零，原弹簧的恢复力也一起没了。

仍设 $\lambda=m\omega^2$，记 $\mu=k_\Sigma-\lambda$，以 $(U_n,V_n)$ 表示振幅。代入时间谐波有
$$
\begin{aligned}
\mu U_n &= k_{\mathrm{in}} V_n+k_{\mathrm{out}}V_{n-1} &&(n\ge1),\\
\mu V_n &= k_{\mathrm{in}} U_n+k_{\mathrm{out}}U_{n+1} &&(n\ge0),\\
(\mu+\kappa-k_{\mathrm{out}})U_0&=k_{\mathrm{in}}V_0 . &&
\end{aligned} \tag{9.1}
$$
这里最后一行是实际端点的力平衡。边界局域模指（9.1）的非零平方可和振幅列，即 $\sum_{n\ge0}(|U_n|^2+|V_n|^2)<\infty$。本文只问落在两条体频带之间的开谱隙内有没有这种模。

**命题 9.1（补偿端的中点模）。** 若 $\kappa=k_{\mathrm{out}}$，在 $\lambda=k_\Sigma$ 处存在边界局域模当且仅当 $k_{\mathrm{in}}<k_{\mathrm{out}}$。此时模空间是一维，振幅为
$$
V_n=0,\qquad U_n=(-r)^n U_0,\qquad r=k_{\mathrm{in}}/k_{\mathrm{out}}. \tag{9.2}
$$
它的绝对振幅每格乘 $r$，格距为 $d$ 时相应衰减长度为 $d/\log(1/r)$。

**证明。** 在 $\lambda=k_\Sigma$ 处 $\mu=0$。补偿端的最后一式给 $V_0=0$，再由第一式递推使全部 $V_n=0$。第二式成为 $U_{n+1}=-rU_n$，所以正有（9.2）。只要 $U_0\ne0$，平方范数和就是 $|U_0|^2\sum_{n\ge0}r^{2n}$，恰在 $r<1$ 有限。由于 $r^n=\exp(-nd\log(1/r)/d)$，得到所述长度。$r=1$ 时没有衰减，也没有开谱隙。

此处只有一类珠子在振动，邻格相位交替变号。这与第八章的绕数为 $-1$ 是同一个参数条件，但论证实际用了补偿端的方程，不能省去这一步。

## 9.2 能在别的谱隙频率藏一个模态吗

**定理 9.2（开谱隙内的完整判别）。** 设 $k_{\mathrm{in}}\ne k_{\mathrm{out}}$。补偿端在开谱隙里只有命题 9.1 的那种可能，即 $\lambda=k_\Sigma$ 且 $k_{\mathrm{in}}<k_{\mathrm{out}}$。如果改成自由端，开谱隙内没有非零平方可和模。

**证明。** 先设 $\mu\ne0$，由（9.1）的第二行消去 $V_n$，对 $n\ge1$ 得
$$
\mu^2 U_n=(k_{\mathrm{in}}^2+k_{\mathrm{out}}^2)U_n
  +k_{\mathrm{in}}k_{\mathrm{out}}(U_{n-1}+U_{n+1}). \tag{9.3}
$$
由第八章的谱带，开隙条件是 $|\mu|<|k_{\mathrm{in}}-k_{\mathrm{out}}|$。故特征乘子 $z$ 满足
$$
z+z^{-1}=\frac{\mu^2-k_{\mathrm{in}}^2-k_{\mathrm{out}}^2}
{k_{\mathrm{in}}k_{\mathrm{out}}}<-2. \tag{9.4}
$$
两根均为负实数且互为倒数，一根 $z\in(-1,0)$，另一根在 $(-\infty,-1)$。平方可和迫使后者系数为零，因此 $U_n=U_0z^n$。若 $U_0=0$，所有 $U_n$ 为零，而 $\mu\ne0$ 又使所有 $V_n=0$，所以非零模必须 $U_0\ne0$。

将 $V_0=(k_{\mathrm{in}}+k_{\mathrm{out}}z)U_0/\mu$ 代入端点方程，得 $\mu(\mu+\kappa-k_{\mathrm{out}})=k_{\mathrm{in}}^2+k_{\mathrm{in}}k_{\mathrm{out}}z$。再用（9.4）化简，得到
$$
\mu(\kappa-k_{\mathrm{out}})
=-k_{\mathrm{out}}^2-k_{\mathrm{in}}k_{\mathrm{out}}z^{-1}. \tag{9.5}
$$
若 $\kappa=k_{\mathrm{out}}$，这迫使 $z=-k_{\mathrm{in}}/k_{\mathrm{out}}$，代入（9.4）却给 $\mu=0$，与假设矛盾。若 $\kappa=0$，则 $\mu=k_{\mathrm{out}}+k_{\mathrm{in}}/z$。把其平方与（9.4）比较，有
$$
(1-z^2)\left(\frac{k_{\mathrm{in}}^2}{z^2}
+\frac{k_{\mathrm{in}}k_{\mathrm{out}}}{z}\right)=0.
$$
因为 $-1<z<0$，这也迫使 $z=-k_{\mathrm{in}}/k_{\mathrm{out}}$ 并给 $\mu=0$，同样矛盾。两个端点都不能在开隙的其他位置支持局域模。

最后回到 $\mu=0$，此时不能用（9.3）代替原来的方程。补偿端已在命题 9.1 处理。自由端下，由（9.1）有 $U_n=(-r)^n U_0,\ V_n=(-1/r)^n V_0$ 且 $V_0=-U_0/r$。若 $r<1$，平方可和必有 $V_0=0$；若 $r>1$，必有 $U_0=0$。但端点把二者绑在一起，在任一情形都迫使全部为零。

这不排除别的边界弹簧或另一类链产生不同的表面模。定理比较的是同一条交替劲度链的两种具体端点，且只在两条体频带之间作判定。

## 9.3 有限条链会留下两个靠得很近的频率

**定理 9.3（有限区间的中点近邻）。** 设 $k_{\mathrm{in}}<k_{\mathrm{out}}$、$r=k_{\mathrm{in}}/k_{\mathrm{out}}$，取 $N\ge1$ 格有限链，两端都接上劲度 $k_{\mathrm{out}}$ 的固定弹簧。则存在一对不同特征值 $\lambda_-,\lambda_+$，满足
$$
\lambda_-+\lambda_+=2k_\Sigma,\qquad
0<|\lambda_\pm-k_\Sigma|\le k_{\mathrm{in}}r^{N-1}. \tag{9.6}
$$
当右边小于 $|k_{\mathrm{in}}-k_{\mathrm{out}}|$ 时，这一对都在第八章的体谱隙内。

**证明。** 有限链的实对称力学矩阵记为 $D_N$。补偿端使对角线全为 $k_\Sigma$；去掉该对角项后，只剩在 $U$ 型与 $V$ 型之间的耦合。为验证至少有一个特征值靠近 $k_\Sigma$，截取半链试振幅 $U_n=(-r)^n,\ V_n=0$，$0\le n<N$，将整列记为 $w$。则 $(D_N-k_\Sigma I)w$ 仅在 $V_{N-1}$ 的位置可能非零，分量为 $-k_{\mathrm{in}}(-r)^{N-1}$。其范数为 $k_{\mathrm{in}}r^{N-1}$，而 $\|w\|\ge1$。若每个 $|\lambda-k_\Sigma|$ 都大于该数，把 $w$ 展开在实对称矩阵的正交特征基上，会推得 $\|(D_N-k_\Sigma I)w\|>k_{\mathrm{in}}r^{N-1}\|w\|$，矛盾。

把所有 $V$ 分量变号、保持 $U$ 分量不动的线性变换，会将 $D_N-k_\Sigma I$ 共轭成它的相反数。因此找到一个靠近中点的特征值后，它关于 $k_\Sigma$ 的镜像也一定是特征值。两者不能恰在中点重合：若 $\lambda=k_\Sigma$，左端方程从 $V_0=0$ 递推到全部 $V_n=0$，右端方程从 $U_{N-1}=0$ 递推到全部 $U_n=0$，不存在非零模。于是得到一对不同特征值及（9.6）。

在长链中，半链振型截到另一端时只留一点很小的扰动，所以有限链中点附近的谱间距随 $N$ 指数变小。式（9.6）给的是特征值 $\lambda=m\omega^2$ 的对称和上界，并不说两条实际角频率以 $\sqrt{k_\Sigma/m}$ 为中心严格对称。

## 延伸阅读

经典交替劲度链的体矩阵如何依赖边界的对称保持，可参阅 [Strain topological metamaterials and revealing hidden topology in higher-order coordinates](https://pmc.ncbi.nlm.nih.gov/articles/PMC10587163/)。这里的半链递推与有限链残差估计只针对本章明确定义的位移模型。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**9.1** 在补偿端取 $k_{\mathrm{in}}=1,\ k_{\mathrm{out}}=3$，并令振幅的平方和为 $1$、$U_0>0$。求 $U_0,U_1,U_2$ 与衰减长度，再求从 $n=N$ 开始的全部振幅平方和。

</div>

<div data-mb-exercise="ch09-ex02">

**9.2** 取 $k_{\mathrm{in}}=1,\ k_{\mathrm{out}}=2,\ \mu=1/2$。计算（9.4）的衰减根，核对它虽然使振幅向右衰减，却不满足补偿端的（9.5）。

</div>

<div data-mb-exercise="ch09-ex03">

**9.3** 对自由端，分别在 $k_{\mathrm{in}}=1,\ k_{\mathrm{out}}=2$ 及 $k_{\mathrm{in}}=2,\ k_{\mathrm{out}}=1$ 时，写出 $\lambda=k_\Sigma$ 的两类振幅递推。指出哪类会增长，以及端点条件如何迫使另一类也为零。

</div>

<div data-mb-exercise="ch09-ex04">

**9.4** 取 $N=4,\ m=2,\ k_{\mathrm{in}}=1,\ k_{\mathrm{out}}=3$，两端都补偿。不算有限矩阵的特征多项式，求（9.6）保证的两个 $\omega^2$ 所在区间，核对它确实落在体谱隙内，并说明二值不可能恰相等。

</div>

<div data-mb-exercise="ch09-ex05">

**9.5** 在无限链上取 $k_{\mathrm{in}}=1,\ k_{\mathrm{out}}=3$。比较两种半链：第一种从原来的 $u_0$ 开始，向固定点补上原来切去的弹簧；第二种从原来的 $v_0$ 开始，同样补上另一侧被切去的弹簧。指出各自的第一根实际连接弹簧的劲度、补偿弹簧劲度、体绕数和开隙局域模是否存在。

</div>
