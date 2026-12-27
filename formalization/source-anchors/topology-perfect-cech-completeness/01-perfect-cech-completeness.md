# #h-99f51e9d4210c3cf 完美满射双向保持 Čech 完备性

教材《点集拓扑》第 188 章定理 188.2；固定原文及哈希见来源索引。

定理 #h-dee2962b0d2e43ea（完美满射保持 Čech 完备性）：设 $X,Y$ 为非空完全正则 Hausdorff 空间，$f:X\to Y$ 为连续闭满射，且每条纤维紧。则 $X$ Čech 完备当且仅当 $Y$ Čech 完备。具体地，若任一侧有紧 Hausdorff 紧化中的 Gδ 稠密嵌入见证，则另一侧在其实际 Stone–Čech 紧化中的嵌入像是 Gδ 集。

证明。定义的 Gδ 紧化见证由定理 187.2 产生完备开覆盖序列，再由定理 187.3 给出原空间在实际 Stone–Čech 紧化中的 Gδ 像，不必预先假定紧化选择无关。设 $p=\beta f:\beta X\to\beta Y$。由定理 188.1，$p^{-1}(e_Y(Y))=e_X(X)$。若 $e_Y(Y)$ 为 Gδ，连续逆像即知 $e_X(X)$ 为 Gδ。反向 $p$ 连续且像紧闭，又含稠密的 $e_Y(Y)$（因为 $f$ 满射），故 $p$ 满射。于是 $p(\beta X\setminus e_X(X))=\beta Y\setminus e_Y(Y)$。若 $e_X(X)=\bigcap_n U_n$ 且 $U_n$ 开，则 $\beta X\setminus e_X(X)=\bigcup_n(\beta X\setminus U_n)$。各闭集紧，其连续像在 Hausdorff 空间 $\beta Y$ 中闭。所以 $e_Y(Y)$ 等于所有开集 $(p(\beta X\setminus U_n))^c$ 的交，得到 Gδ 性。两边的 Stone–Čech 稠密嵌入提供定义所需紧化见证。这里不用推广到非满射或一般连续满射。
