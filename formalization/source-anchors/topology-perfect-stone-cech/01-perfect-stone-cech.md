# #h-27967e6712afe4e3 完美映射的 Stone–Čech 延拓保留纤维

教材《点集拓扑》第 188 章定理 188.1；固定原文及哈希见来源索引。

定理 #h-adebb464ec2b8849（完美映射的 Stone–Čech 延拓保留原空间纤维）：设 $f:X\to Y$ 为完全正则 Hausdorff 空间间的连续闭满射，且每条纤维紧。写 $e_X:X\hookrightarrow\beta X$ 与 $e_Y:Y\hookrightarrow\beta Y$ 为 Stone–Čech 稠密嵌入，$\beta f$ 为 $e_Y\circ f$ 的连续延拓。则对任意 $y\in Y$，$$(\beta f)^{-1}(\{e_Y(y)\})=e_X(f^{-1}(\{y\})),$$ 并有 $$(\beta f)^{-1}(e_Y(Y))=e_X(X).$$

证明。延拓性质立即给出原纤维像包含于延拓纤维。若 $z\in\beta X$ 在 $e_Y(y)$ 的纤维中却不在原纤维像，后者紧、因 Hausdorff 性而闭，所以可以取不交开集 $O,P$ 分别包含整个原纤维像及 $z$。令 $U=e_X^{-1}(O)$，则 $V=Y\setminus f(X\setminus U)$ 是含 $y$ 的开集，其原像包含于 $U$。因 $e_Y$ 为嵌入，取 $\beta Y$ 中开集 $\widetilde V$ 使 $e_Y^{-1}(\widetilde V)=V$。开集 $(\beta f)^{-1}(\widetilde V)\cap P$ 含 $z$，而 $e_X(X)$ 稠密，故存在 $x\in X$ 的像落在此集。由延拓性质，$f(x)\in V$，于是 $e_X(x)\in O$；但该像也在 $P$ 中，矛盾。得到逐点纤维等式。对 $y\in Y$ 合并这些等式，再用 $\beta f(e_X(x))=e_Y(f(x))$，得到第二条等式。实际不需要 $f$ 满射来证明这两条等式。
