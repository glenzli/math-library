# #h-b53183fb1ca6d25a 复标量 Newton 符号迭代的 Cayley 公式

教材来源为《线性代数》第194章习题194.4及其配答。固定 Git 修订见同名来源索引，原题标记为 ch194-ex04，原答标记为 ch194-ex04-answer。

习题 #h-f95b25face7b8446（练习194.4）。对右半平面初值 $\lambda=1+i$，求 Cayley 变换 $R=(\lambda-1)/(\lambda+1)$ 的模，并用式 (194.6) 确定实际 Newton 迭代的极限。

解答 #h-acbfa379a23dacef（对应 @h-f95b25face7b8446）。初值的 Cayley 分母是 $2+i$。用其共轭化简得
$$
R=\frac{i}{2+i}=\frac{1+2i}{5},\qquad |R|=\frac{\sqrt5}{5}=\frac{1}{\sqrt5}<1.
$$
将已证右半平面迭代定理 @h-eff104ea68a2196c 用于一阶复矩阵 $[\lambda]$。其唯一元素按 $X_0=\lambda$、$X_{j+1}=(X_j+X_j^{-1})/2$ 递推，式 (194.6) 给出
$$
X_j=\frac{1+R^{2^j}}{1-R^{2^j}} .
$$
因 $|R|<1$，$1\pm R^{2^j}$ 均非零。因此各次迭代所需的 $X_j$ 也非零，且 $X_j+1=2/(1-R^{2^j})$。当 $j\to\infty$ 时 $R^{2^j}\to0$，所求极限为 $1$。初值实部为 $1$，对应右半平面的正符号。单位方向 $\lambda/|\lambda|$ 具有非零虚部。
