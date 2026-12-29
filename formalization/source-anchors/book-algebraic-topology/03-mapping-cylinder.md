# #h-cc89d0f9a3c71c62 映射柱

命题 #h-2929ebe5265aabf7（映射柱的端点）：映射 $i:X\to M_f$ 与 $j:Y\to M_f$ 都是嵌入。$j(Y)$ 是 $M_f$ 的强变形收缩核。复合 $X\xrightarrow{i}M_f\to Y$ 严格等于 $f$，其中第二个映射是到 $Y$ 的收缩映射。

证明：设 $q:Z\to M_f$ 是商映射。$r([x,t])=f(x)$ 和 $r(j(y))=y$ 在识别的点上取同一值，且在 $Z$ 的两个分支上都由连续映射给出。因此 $r:M_f\to Y$ 连续，满足 $rj=\operatorname{id}_Y$ 与 $ri=f$。$j$ 连续且以 $r|_{j(Y)}$ 为逆，故为嵌入。$i$ 是连续单射。对任意开集 $O\subseteq X$，开集 $O\times(0,1]\subseteq Z$ 是完整的等价类的并，其商像在 $M_f$ 中开。这个商像与 $i(X)$ 的交恰为 $i(O)$，故 $i$ 是嵌入。

令

$$
H([x,t],s)=[x,(1-s)t],\qquad H(j(y),s)=j(y).
$$

这是从 $Z\times I$ 的两个开闭分支上的连续公式得到的。由于 $[x,0]=j(f(x))$，公式在每个 $s$ 都尊重粘合关系。引理 1.3 给出 $H$ 的联合连续性。它从 $\operatorname{id}_{M_f}$ 变到 $jr$，且逐点固定 $j(Y)$，故完成强变形收缩。

习题 #h-166ecef45d4f0f1c（恒等映射的映射柱）：给定空间 $X$，构造 $M_{\operatorname{id}_X}$ 与 $X\times I$ 的同胚，并说明 $j(X)$ 在这个同胚下的位置。

解答 #h-e404b50d4a97ed52（对应 @h-166ecef45d4f0f1c）：从 $(X\times I)\amalg X$ 到 $X\times I$，在第一支上取恒等映射，在第二支上取 $x\mapsto(x,0)$。两个公式对粘合的点取同一值，因而下降为连续映射 $M_{\operatorname{id}_X}\to X\times I$。反向映射取 $(x,s)\mapsto[x,s]$，由商映射在第一支上的限制给出。两映射的复合在每个代表上都是恒等，特别地 $j(x)=[x,0]$，所以 $j(X)$ 对应 $X\times\{0\}$。
